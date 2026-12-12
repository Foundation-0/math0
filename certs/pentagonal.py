"""Euler recurrence. Coefficients and offsets are local to this implementation."""


def counts(limit):
    result = [1]
    for n in range(1, limit + 1):
        value = 0
        k = 1
        while True:
            left = n - k * (3 * k - 1) // 2
            if left < 0:
                break
            pair = result[left]
            if left >= k:
                pair += result[left - k]
            value += pair if k % 2 else -pair
            k += 1
        result.append(value)
    return result
