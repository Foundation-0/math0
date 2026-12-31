"""Risk scores fitted on a chosen panel, and the metrics used to judge them.

Every panel, whoever chose it, is scored by the same decoders, so differences between methods come
from the panel and not from the classifier.
"""

from __future__ import annotations

import numpy as np
from scipy.special import expit, logsumexp
from scipy.stats import rankdata

from .nuisance import ledoit_wolf


class MixtureLDA:
    """Healthy versus any disease subtype: Gaussian classes with one shared covariance.

    The covariance is the pooled within-class covariance of the training rows, shrunk by Ledoit-Wolf.
    """

    def fit(self, X, subtype):
        r = int(subtype.max())
        self.sd = X.std(axis=0)
        Z = X / self.sd
        self.means = np.array([Z[subtype == t].mean(axis=0) for t in range(r + 1)])
        S, _ = ledoit_wolf(Z - self.means[subtype])
        self.L = np.linalg.cholesky(S)
        self.weights = np.array([np.mean(subtype[subtype > 0] == t) for t in range(1, r + 1)])
        self.M = np.linalg.solve(self.L, self.means.T).T
        return self

    def score(self, X):
        """Log likelihood ratio of disease against healthy."""
        E = np.linalg.solve(self.L, (X / self.sd).T).T
        quad = -0.5 * np.sum((E[:, None, :] - self.M[None, :, :]) ** 2, axis=2)
        return logsumexp(quad[:, 1:] + np.log(self.weights), axis=1) - quad[:, 0]


class RidgeLogistic:
    """Logistic regression with a small ridge penalty, by Newton steps."""

    def __init__(self, ridge=1.0):
        self.ridge = ridge

    def fit(self, X, subtype):
        y = (subtype > 0).astype(float)
        self.mean, self.sd = X.mean(axis=0), X.std(axis=0)
        Z = np.column_stack([np.ones(len(y)), (X - self.mean) / self.sd])
        pen = np.full(Z.shape[1], self.ridge)
        pen[0] = 0.0
        b = np.zeros(Z.shape[1])
        for _ in range(50):
            q = expit(Z @ b)
            step = np.linalg.solve((Z * (q * (1 - q))[:, None]).T @ Z + np.diag(pen + 1e-9),
                                   Z.T @ (y - q) - pen * b)
            b += step
            if np.max(np.abs(step)) < 1e-9:
                break
        self.b, self.prior_logit = b, np.log(y.mean() / (1 - y.mean()))
        return self

    def score(self, X):
        """Log odds with the training prevalence removed."""
        return self.b[0] + (X - self.mean) / self.sd @ self.b[1:] - self.prior_logit


def roc_auc(score, y):
    y = np.asarray(y, dtype=bool)
    n1, n0 = int(y.sum()), int((~y).sum())
    return float((rankdata(score)[y].sum() - n1 * (n1 + 1) / 2) / (n1 * n0))


def threshold_at_specificity(control_scores, spec):
    """Smallest control score t for which at least ``spec`` of controls satisfy score <= t."""
    s = np.sort(control_scores)
    return float(s[int(np.ceil(spec * s.size - 1e-9)) - 1])


def sensitivity_at_specificity(score, y, spec):
    y = np.asarray(y, dtype=bool)
    return float(np.mean(score[y] > threshold_at_specificity(score[~y], spec)))


def brier(llr, y, prevalence):
    q = expit(llr + np.log(prevalence / (1 - prevalence)))
    return float(np.mean((q - np.asarray(y, dtype=float)) ** 2))
