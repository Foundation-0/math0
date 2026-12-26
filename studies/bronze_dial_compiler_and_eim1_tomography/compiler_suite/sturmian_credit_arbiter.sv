// Step 7: P:Q balanced-carry credit arbiter for two clients. One add and one compare per slot.
// Over any run of contended slots, client A's grants stay within one slot of its fair share P/(P+Q). The credit moves only when both
// clients ask, so an idle client neither saves up credit nor wastes a slot. A lone request is always granted.
//
// STATUS: NOT simulated, linted or synthesized with an SV tool (none is installed here). sim_credit_arbiter.py evaluates the assign
// expressions below at their declared widths and compares them with a golden model. That is a check on the arithmetic, not an RTL sign-off.
module sturmian_credit_arbiter #(
  parameter int unsigned P = 8,
  parameter int unsigned Q = 5,
  localparam int unsigned M = P + Q,
  localparam int unsigned W = $clog2(2 * M)
) (
  input  logic clk,
  input  logic rst_n,
  input  logic req_a,
  input  logic req_b,
  output logic gnt_a,
  output logic gnt_b
);
  if (P < 1 || Q < 1) $error("P and Q must both be at least 1");

  logic [W-1:0] acc, acc_next, sum, sum_wrap, charged;
  logic both, a_wins;

  assign both     = req_a & req_b;
  assign sum      = acc + W'(P);
  assign a_wins   = sum >= W'(M);
  assign gnt_a    = req_a & (~req_b | a_wins);
  assign gnt_b    = req_b & (~req_a | ~a_wins);
  assign sum_wrap = sum - W'(M);
  assign charged  = a_wins ? sum_wrap : sum;
  assign acc_next = both ? charged : acc;

  always_ff @(posedge clk or negedge rst_n)
    if (!rst_n) acc <= '0;
    else        acc <= acc_next;
endmodule
