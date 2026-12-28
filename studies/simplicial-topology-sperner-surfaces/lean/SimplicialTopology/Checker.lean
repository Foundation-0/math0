import SimplicialTopology.SpernerBrouwer
import SimplicialTopology.SurfaceChecks
import SimplicialTopology.RankCertificate
import SimplicialTopology.Planarity

/-!
# The certificate checker

A certificate is a kind number and a list of integer rows. The checker accepts
it or names the first fault. Six kinds cover chain complexes, Betti numbers
modulo two, Sperner's lemma, oriented and non-oriented surfaces, and planar
obstructions. `Certificates.lean` proves that acceptance implies the claim.
-/

namespace SimplicialTopology

/-- A certificate: kind and rows. -/
abbrev Cert := Nat × List (List Int)

/-- All reasons for a refusal. -/
inductive Fault
  | unknownKind | rowCount | rowShape | negativeEntry | vertexRepeated
  | edgeOrder | edgeRepeated | edgeVertexMissing
  | triangleOrder | triangleRepeated | triangleEdgeMissing
  | tetOrder | tetRepeated | tetTriangleMissing
  | lengthMismatch | boundaryThreeWrong | boundaryTwoWrong
  | witnessRow | chainIndex | witnessCount | rankOneWrong | rankTwoWrong | rankThreeWrong
  | eulerWrong | bettiWrong
  | tetsPresent | cornerWrong | sideEdgeWrong | innerEdgeWrong | colourRange | spernerCondition
  | rainbowCountWrong
  | edgeDegree | notConnected | ringBroken | signWrong | orientationWrong
  | walkWrong | halfWrong
  | subgraphVertex | subgraphEdge | girthWrong | triangleFound | boundHolds
deriving DecidableEq, Repr

/-- The number of a fault; `0` is kept for acceptance. -/
def Fault.code : Fault → Nat
  | .unknownKind => 1 | .rowCount => 2 | .rowShape => 3 | .negativeEntry => 4
  | .vertexRepeated => 5 | .edgeOrder => 6 | .edgeRepeated => 7 | .edgeVertexMissing => 8
  | .triangleOrder => 9 | .triangleRepeated => 10 | .triangleEdgeMissing => 11
  | .tetOrder => 12 | .tetRepeated => 13 | .tetTriangleMissing => 14
  | .lengthMismatch => 15 | .boundaryThreeWrong => 16 | .boundaryTwoWrong => 17
  | .witnessRow => 18 | .chainIndex => 19 | .witnessCount => 20 | .rankOneWrong => 21
  | .rankTwoWrong => 22 | .rankThreeWrong => 23 | .eulerWrong => 24 | .bettiWrong => 25
  | .tetsPresent => 26 | .cornerWrong => 27 | .sideEdgeWrong => 28 | .innerEdgeWrong => 29
  | .colourRange => 30 | .spernerCondition => 31 | .rainbowCountWrong => 32
  | .edgeDegree => 33 | .notConnected => 34 | .ringBroken => 35 | .signWrong => 36
  | .orientationWrong => 37 | .walkWrong => 38 | .halfWrong => 39
  | .subgraphVertex => 40 | .subgraphEdge => 41 | .girthWrong => 42 | .triangleFound => 43
  | .boundHolds => 44

/-- Go on if the test holds, stop with the fault otherwise. -/
def need (b : Bool) (f : Fault) (k : Option Fault) : Option Fault :=
  match b with
  | true => k
  | false => some f

theorem need_none {b : Bool} {f : Fault} {k : Option Fault} :
    need b f k = none ↔ b = true ∧ k = none := by
  cases b <;> simp [need]

/-! ## Reading rows -/

/-- No repeated entry. -/
def nodupB {α : Type} [BEq α] : List α → Bool
  | [] => true
  | a :: t => !t.contains a && nodupB t

theorem nodupB_sound {α : Type} [BEq α] [LawfulBEq α] : ∀ {L : List α}, nodupB L = true → L.Nodup
  | [], _ => List.nodup_nil
  | a :: t, h => by
    rw [nodupB, Bool.and_eq_true, Bool.not_eq_true'] at h
    rw [List.nodup_cons]
    exact ⟨fun hm => by rw [List.contains_iff_mem.2 hm] at h; simp at h, nodupB_sound h.2⟩

def pairUp : List Nat → List Edge
  | a :: b :: t => (a, b) :: pairUp t
  | _ => []

def tripUp : List Nat → List Tri
  | a :: b :: c :: t => (a, b, c) :: tripUp t
  | _ => []

def quadUp : List Nat → List Tet
  | a :: b :: c :: d :: t => (a, b, c, d) :: quadUp t
  | _ => []

/-- Four lists of simplices, not yet checked. -/
structure Raw where
  verts : List Nat
  edges : List Edge
  tris : List Tri
  tets : List Tet

/-- Read the four rows of simplices. -/
def decode (v e t q : List Int) : Raw :=
  ⟨v.map Int.toNat, pairUp (e.map Int.toNat), tripUp (t.map Int.toNat), quadUp (q.map Int.toNat)⟩

def nonneg (L : List Int) : Bool := L.all (fun a => decide (0 ≤ a))

/-- Tests for a graph, each with its fault. -/
def checkGraph (v : List Nat) (e : List Edge) (k : Option Fault) : Option Fault :=
  need (nodupB v) .vertexRepeated <|
  need (e.all (fun x => decide (x.1 < x.2))) .edgeOrder <|
  need (nodupB e) .edgeRepeated <|
  need (e.all (fun x => v.contains x.1 && v.contains x.2)) .edgeVertexMissing k

/-- Tests for a complex, each with its fault. -/
def checkRaw (r : Raw) (k : Option Fault) : Option Fault :=
  checkGraph r.verts r.edges <|
  need (r.tris.all (fun x => decide (x.1 < x.2.1) && decide (x.2.1 < x.2.2))) .triangleOrder <|
  need (nodupB r.tris) .triangleRepeated <|
  need (r.tris.all (fun x => (triFaces x).all (fun f => r.edges.contains f))) .triangleEdgeMissing <|
  need (r.tets.all (fun x => decide (x.1 < x.2.1) && (decide (x.2.1 < x.2.2.1) &&
    decide (x.2.2.1 < x.2.2.2)))) .tetOrder <|
  need (nodupB r.tets) .tetRepeated <|
  need (r.tets.all (fun x => (tetFaces x).all (fun f => r.tris.contains f))) .tetTriangleMissing k

/-- Read and test the four rows of simplices, then go on with the decoded lists. -/
def withRaw (v e t q : List Int) (k : Raw → Option Fault) : Option Fault :=
  need (e.length % 2 == 0 && (t.length % 3 == 0 && q.length % 4 == 0)) .rowShape <|
  need (nonneg v && (nonneg e && (nonneg t && nonneg q))) .negativeEntry <|
  checkRaw (decode v e t q) (k (decode v e t q))

/-! ## Coefficients along a list of cells -/

/-- The coefficient of a cell, read off along the list of cells. -/
def coefOf {σ : Type} [DecidableEq σ] : List σ → List Int → σ → Int
  | a :: L, c :: cs, s => if s = a then c else coefOf L cs s
  | _, _, _ => 0

/-- Sum of `c * inc a y` along both lists, skipping zero coefficients. -/
def zipSum {σ : Type} (f : σ → Int) : List σ → List Int → Int
  | a :: L, c :: cs => if c = 0 then zipSum f L cs else c * f a + zipSum f L cs
  | _, _ => 0

/-- Pointwise comparison of a function with a row, along the cells. -/
def matchesB {σ : Type} (f : σ → Int) : List σ → List Int → Bool
  | a :: L, c :: cs => f a == c && matchesB f L cs
  | [], [] => true
  | _, _ => false

/-! ## The six kinds -/

/-- Kind 0: a 3-chain with its boundary, and a 2-chain with its boundary. -/
def checkChain (r : Raw) (c3 b2 c2 b1 : List Int) : Option Fault :=
  need (c3.length == r.tets.length && (b2.length == r.tris.length &&
    (c2.length == r.tris.length && b1.length == r.edges.length))) .lengthMismatch <|
  need (matchesB (fun f => zipSum (fun q => inc3 q f) r.tets c3) r.tris b2) .boundaryThreeWrong <|
  need (matchesB (fun f => zipSum (fun t => inc2 t f) r.tris c2) r.edges b1) .boundaryTwoWrong none

/-- Look up cells by position. -/
def pick {σ : Type} (L : List σ) : List Int → Option (List σ)
  | [] => some []
  | i :: is => match i with
    | .negSucc _ => none
    | .ofNat n => match L[n]?, pick L is with
      | some a, some r => some (a :: r)
      | _, _ => none

/-- A witness row `[kind, pivot, cells...]` of the wanted kind, decoded. -/
def readRows {σ τ : Type} (L : List σ) (N : List τ) (k : Int) :
    List (List Int) → Option (List (List σ × τ))
  | [] => some []
  | (j :: p :: is) :: rows =>
    if j = k then match pick N [p], pick L is, readRows L N k rows with
      | some [y], some c, some r => some ((c, y) :: r)
      | _, _, _ => none
    else readRows L N k rows
  | _ :: rows => readRows L N k rows

/-- One rank certificate: read both lists, compare their number with the number of cells, and
test the echelon forms. -/
def checkRank {σ τ : Type} [DecidableEq σ] (inc : σ → τ → F2) (L : List σ) (N : List τ)
    (i j : Int) (rows : List (List Int)) (f : Fault) (k : Nat → Option Fault) : Option Fault :=
  match readRows L N i rows, readRows L L j rows with
  | some A, some B =>
    need (A.length + B.length == L.length) .witnessCount <|
    need (rankB inc N A B) f (k A.length)
  | _, _ => some .chainIndex

/-- Kind 1: Euler characteristic and Betti numbers modulo two, with rank witnesses. Rows of kinds
1, 2, 3 give boundaries in echelon form in degrees 0, 1, 2; rows of kinds 4, 5, 6 give cycles in
echelon form in degrees 1, 2, 3. -/
def checkEuler (r : Raw) (claim : List Int) (rows : List (List Int)) : Option Fault :=
  need (claim.length == 5) .lengthMismatch <|
  need (rows.all (fun w => match w with
    | j :: _ :: _ => decide (1 ≤ j) && decide (j ≤ 6)
    | _ => false)) .witnessRow <|
  checkRank inc1 r.edges r.verts 1 4 rows .rankOneWrong fun r1 =>
  checkRank inc2 r.tris r.edges 2 5 rows .rankTwoWrong fun r2 =>
  checkRank inc3 r.tets r.tris 3 6 rows .rankThreeWrong fun r3 =>
  need (claim.head? == some ((r.verts.length : Int) - r.edges.length + r.tris.length
    - r.tets.length)) .eulerWrong <|
  need (claim.tail == [(r.verts.length : Int) - r1, (r.edges.length : Int) - r1 - r2,
    (r.tris.length : Int) - r2 - r3, (r.tets.length : Int) - r3]) .bettiWrong none

/-- The colouring given by a row along the vertices. -/
def colourOf (v : List Nat) (c : List Int) (u : Nat) : Fin 3 :=
  match coefOf v c u with
  | .ofNat 0 => 0
  | .ofNat 1 => 1
  | _ => 2

/-- Kind 2: a triangulated region with three sides, a Sperner colouring, and the number of its
rainbow triangles. -/
def checkSperner (r : Raw) (s01 s12 s02 cols : List Int) (count : List Int) : Option Fault :=
  let a := s01.map Int.toNat
  let b := s12.map Int.toNat
  let d := s02.map Int.toNat
  let bd := pathEdges a ++ pathEdges b ++ pathEdges d
  need (r.tets.isEmpty) .tetsPresent <|
  need (cols.length == r.verts.length && count.length == 1) .lengthMismatch <|
  need (nonneg s01 && (nonneg s12 && nonneg s02)) .negativeEntry <|
  need (a.head?.isSome && (a.head? == d.head? && (b.head?.isSome && (a.getLast? == b.head? &&
    (d.head?.isSome && b.getLast? == d.getLast?))))) .cornerWrong <|
  need (nodupB bd && bd.all (fun e => r.edges.contains e && triCount r.tris e == 1))
    .sideEdgeWrong <|
  need (r.edges.all (fun e => bd.contains e || triCount r.tris e == 2)) .innerEdgeWrong <|
  need (cols.all (fun c => decide (0 ≤ c) && decide (c ≤ 2))) .colourRange <|
  need (a.all (fun u => colourOf r.verts cols u != 2) && (b.all (fun u => colourOf r.verts cols u != 0)
    && d.all (fun u => colourOf r.verts cols u != 1))) .spernerCondition <|
  need (count == [((r.tris.countP (isRainbow (colourOf r.verts cols)) : Nat) : Int)])
    .rainbowCountWrong none

/-- Common part of kinds 3 and 4: a connected closed surface. -/
def checkSurface (r : Raw) (k : Option Fault) : Option Fault :=
  need (r.tets.isEmpty) .tetsPresent <|
  need (r.edges.all (fun e => triCount r.tris e == 2)) .edgeDegree <|
  need (connectedB r.verts r.tris) .notConnected <|
  need (r.verts.all (ringB r.tris)) .ringBroken k

/-- Kind 3: signs that orient a closed surface. -/
def checkOrientable (r : Raw) (signs : List Int) : Option Fault :=
  checkSurface r <|
  need (signs.length == r.tris.length) .lengthMismatch <|
  need (signs.all (fun s => s == 1 || s == -1)) .signWrong <|
  need (r.edges.all (fun e => zipSum (fun t => inc2 t e) r.tris signs == 0)) .orientationWrong none

/-- Kind 4: a walk that reverses orientation, and the torsion cycle. -/
def checkNonorientable (r : Raw) (walk half : List Int) : Option Fault :=
  checkSurface r <|
  need (half.length == r.edges.length) .lengthMismatch <|
  match pick r.tris walk with
  | none => some .chainIndex
  | some w =>
    need (reversingB r.tris w) .walkWrong <|
    need (matchesB (fun e => lsum r.tris (fun t => inc2 t e)) r.edges (half.map (fun c => 2 * c)))
      .halfWrong none

/-- Kind 5: a graph and a subgraph with too many edges for the plane. -/
def checkPlanar (v : List Nat) (e : List Edge) (hv : List Nat) (he : List Edge) (g : List Int) :
    Option Fault :=
  need (hv.all (fun x => v.contains x)) .subgraphVertex <|
  need (he.all (fun x => e.contains x)) .subgraphEdge <|
  match g with
  | [3] => need (decide (3 ≤ hv.length) && decide (3 * hv.length < he.length + 6)) .boundHolds none
  | [4] =>
    need (triangleFreeB he) .triangleFound <|
    need (decide (3 ≤ hv.length) && decide (2 * hv.length < he.length + 4)) .boundHolds none
  | _ => some .girthWrong

/-- **The checker.** `none` means acceptance. -/
def check : Cert → Option Fault
  | (0, rows) => match rows with
    | [v, e, t, q, c3, b2, c2, b1] => withRaw v e t q (fun r => checkChain r c3 b2 c2 b1)
    | _ => some .rowCount
  | (1, rows) => match rows with
    | v :: e :: t :: q :: claim :: w => withRaw v e t q (fun r => checkEuler r claim w)
    | _ => some .rowCount
  | (2, rows) => match rows with
    | [v, e, t, q, s01, s12, s02, cols, count] =>
      withRaw v e t q (fun r => checkSperner r s01 s12 s02 cols count)
    | _ => some .rowCount
  | (3, rows) => match rows with
    | [v, e, t, q, signs] => withRaw v e t q (fun r => checkOrientable r signs)
    | _ => some .rowCount
  | (4, rows) => match rows with
    | [v, e, t, q, walk, half] => withRaw v e t q (fun r => checkNonorientable r walk half)
    | _ => some .rowCount
  | (5, rows) => match rows with
    | [v, e, hv, he, g] =>
      need (e.length % 2 == 0 && he.length % 2 == 0) .rowShape <|
      need (nonneg v && (nonneg e && (nonneg hv && nonneg he))) .negativeEntry <|
      checkGraph (v.map Int.toNat) (pairUp (e.map Int.toNat)) <|
      checkGraph (hv.map Int.toNat) (pairUp (he.map Int.toNat)) <|
      checkPlanar (v.map Int.toNat) (pairUp (e.map Int.toNat)) (hv.map Int.toNat)
        (pairUp (he.map Int.toNat)) g
    | _ => some .rowCount
  | _ => some .unknownKind

/-- Verdict as a number: `0` for acceptance, the fault code otherwise. -/
def verdict (c : Cert) : Nat :=
  match check c with
  | none => 0
  | some f => f.code

/-! ## Mutations -/

/-- One edit of a certificate. -/
inductive Edit
  | setEntry (row col : Nat) (value : Int)
  | dropEntry (row col : Nat)
  | addEntry (row : Nat) (value : Int)
  | swapEntries (row col1 col2 : Nat)
  | dropRow (row : Nat)
  | doubleRow (row : Nat)
  | setKind (kind : Nat)

/-- Exchange two entries of a row. -/
def swapAt (L : List Int) (i j : Nat) : List Int :=
  match L[i]?, L[j]? with
  | some a, some b => (L.set i b).set j a
  | _, _ => L

/-- Apply an edit. Positions outside the certificate leave it unchanged. -/
def Edit.apply : Edit → Cert → Cert
  | .setEntry r c v, (k, rows) => (k, rows.modify r (fun L => L.set c v))
  | .dropEntry r c, (k, rows) => (k, rows.modify r (fun L => L.eraseIdx c))
  | .addEntry r v, (k, rows) => (k, rows.modify r (fun L => L ++ [v]))
  | .swapEntries r i j, (k, rows) => (k, rows.modify r (fun L => swapAt L i j))
  | .dropRow r, (k, rows) => (k, rows.eraseIdx r)
  | .doubleRow r, (k, rows) => (k, rows.take (r + 1) ++ rows.drop r)
  | .setKind n, (_, rows) => (n, rows)

/-- Apply several edits in order. -/
def applyAll (c : Cert) (es : List Edit) : Cert := es.foldl (fun c e => e.apply c) c

end SimplicialTopology
