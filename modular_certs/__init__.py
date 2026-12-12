"""Integer certificates for the full modular group and classical q-series."""

from .certificate import generate, verify
from .geometry import (
    I, S, T, class_number, decompose, discriminant, is_reduced, reduce_form,
    reduced_forms, replay, transform,
)
from .series import (
    bernoulli, delta_jacobi, delta_product, eisenstein, j_invariant, partitions,
)

__all__ = (
    "generate", "verify", "I", "S", "T", "class_number", "decompose",
    "discriminant", "is_reduced", "reduce_form", "reduced_forms", "replay",
    "transform", "bernoulli", "delta_jacobi", "delta_product", "eisenstein",
    "j_invariant", "partitions",
)
