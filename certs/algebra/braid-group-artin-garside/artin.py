"""Faithful left action of braids on freely reduced words in F_n."""

from itertools import chain


def reduce_word(letters):
    stack = []
    for x in letters:
        if stack and stack[-1] == -x:
            stack.pop()
        else:
            stack.append(x)
    return tuple(stack)


def _inverse(w):
    return tuple(-x for x in reversed(w))


def images(n, word):
    """Images of x_1 through x_n. Appending a letter precomposes its action."""
    if type(n) is not int or n < 2:
        raise ValueError("invalid rank")
    basis = [(k,) for k in range(1, n + 1)]
    for g in word:
        if type(g) is not int or not 0 < abs(g) < n:
            raise ValueError("invalid Artin generator")
        i = abs(g) - 1
        a, b = basis[i:i + 2]
        if g > 0:
            basis[i], basis[i + 1] = reduce_word(chain(a, b, _inverse(a))), a
        else:
            basis[i], basis[i + 1] = b, reduce_word(chain(_inverse(b), a, b))
    return tuple(basis)


class _Words:
    """An acyclic grammar of reduced words. Negating a node inverts its word."""

    def __init__(self, n):
        self.parts = [()] * (n + 1)
        self.size = [0] + [1] * n
        self.ends = [(k, k) for k in range(n + 1)]
        self.index = {}

    def split(self, k):
        return self.parts[k] if k > 0 else _inverse(self.parts[-k])

    def first(self, k):
        return self.ends[k][0] if k > 0 else -self.ends[-k][1]

    def _node(self, a, b):
        if not a or not b:
            return a or b
        if self.first(-a) == self.first(b):
            raise ArithmeticError("uncancelled inverse pair")
        if (a, b) in self.index:
            return self.index[a, b]
        k = len(self.size)
        self.parts.append((a, b))
        self.size.append(self.size[abs(a)] + self.size[abs(b)])
        self.ends.append((self.first(a), -self.first(-b)))
        self.index[a, b] = k
        self.index[-b, -a] = -k
        return k

    def _pack(self, stack):
        node = 0
        while stack:
            node = self._node(stack.pop(), node)
        return node

    def join(self, a, b):
        """Remove the common suffix of a and b^-1 before concatenating."""
        if not a or not b:
            return a or b
        left, right = [a], [-b]
        while left and right and self.first(-left[-1]) == self.first(-right[-1]):
            x, y = left[-1], right[-1]
            if x == y:
                left.pop()
                right.pop()
            elif self.size[abs(x)] >= self.size[abs(y)]:
                left.extend(self.split(left.pop()))
            else:
                right.extend(self.split(right.pop()))
        return self._node(self._pack(left), -self._pack(right))

    def act(self, n, word):
        roots = list(range(1, n + 1))
        for g in word:
            if type(g) is not int or not 0 < abs(g) < n:
                raise ValueError("invalid Artin generator")
            i = abs(g) - 1
            a, b = roots[i:i + 2]
            if g > 0:
                roots[i:i + 2] = self.join(self.join(a, b), -a), a
            else:
                roots[i:i + 2] = b, self.join(self.join(-b, a), b)
        return tuple(roots)


def compressed(n, word):
    """Return signed child pairs, image roots and exact reduced lengths."""
    if type(n) is not int or n < 2:
        raise ValueError("invalid rank")
    words = _Words(n)
    roots = words.act(n, word)
    return words.parts[n + 1:], roots, tuple(words.size[abs(k)] for k in roots)


def equivalent(n, left, right):
    """Decide equality by reducing the images of left times right inverse.

    Evaluating the composite avoids comparing exponentially long images
    which may have entirely different binary parses.
    """
    if type(n) is not int or n < 2:
        raise ValueError("invalid rank")
    right = tuple(right)
    if any(type(g) is not int or not 0 < abs(g) < n for g in right):
        raise ValueError("invalid Artin generator")
    roots = _Words(n).act(n, chain(left, _inverse(right)))
    # Every internal node is reduced and has at least two letters.
    return roots == tuple(range(1, n + 1))
