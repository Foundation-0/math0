# Catalytic time and space study

This study examines how a computation can borrow working bits and restore them after use. It includes exact space counts, graph endpoint examples and executable checks for readers studying time and space trade-offs.

The report describes a two-tape family whose registered budget falls below the padded step count at 793 steps, with 792 bits. A separate packed controller reaches 733 bits at 734 requested steps. These counts use different controller layouts and do not measure running time or hardware memory.

The graph examples cover deterministic endpoint queries and show when borrowed state can be restored. A lower bound covers a stream that cannot be read again and must answer a later query.

## Files and checks


- [Report](SWARM_CATALYTIC_SQRT_SPACE_REPORT.md): assumptions, results and limitations.

- [Specification](CATALYTIC_SQRT_SPACE_SPEC.md), [graph bounds](GRAPH_BOUNDS.md), [ring notes](RING_NOTES.md), [block construction](WILLIAMS_BLOCKS.md), [interfaces](INTERFACES.md) and [explanation](SOP27_WHY_PEEL_CATALYTIC.md): details and proofs.

- `implicit_endpoints.py`: a bounded fan-in endpoint circuit, checked against the included direct evaluator and tree evaluator.

- `packed_budget.py`: an integer controller and its space counts, including the 734-step example. The result is a budget calculation, not an execution benchmark.

- `VERIFICATION.txt`: output from the checks. `SHA256SUMS.txt`: file digests.

Run `bash verify_bundle.sh` and `sha256sum -c SHA256SUMS.txt` from this directory. The first command runs every included script in three isolated modes, compares their output, checks for empty standard error and rejects bytecode caches.
