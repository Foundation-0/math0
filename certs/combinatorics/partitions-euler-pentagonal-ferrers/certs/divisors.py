"""Logarithmic derivative of the partition product, with exact division."""


def solve(limit):
    sigma = [0] * (limit + 1)
    for divisor in range(1, limit + 1):
        for multiple in range(divisor, limit + 1, divisor):
            sigma[multiple] += divisor

    coefficients = [0] * (limit + 1)
    coefficients[0] = 1
    for degree in range(1, limit + 1):
        numerator = sum(sigma[degree - j] * coefficients[j] for j in range(degree))
        quotient, remainder = divmod(numerator, degree)
        if remainder:
            raise ArithmeticError(f"inexact divisor recurrence at {degree}")
        coefficients[degree] = quotient
    return coefficients, sigma
