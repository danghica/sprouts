# Formal verification status

The requested complete verification is **not finished**. No missing obligation
is represented by `sorry`, an axiom, or an assumed implementation-correctness
theorem. Passing the assumption audit establishes integrity of the existing
proofs, not completion of the requirements below.

## Independent rules

`Sprouts/Rules.lean` defines `LegalMove` independently of the implementation:
existing endpoints, per-endpoint capacity with loops counted twice, a fresh
strictly interior marker, matching curve endpoints, a simple polygonal curve,
and avoidance of all old lines and spots except the selected endpoints.

`SimpleCurve` quantifies over points on affine rational segments, including
points between stored vertices. Nonadjacent segments may not touch. Neighboring
segments may meet only at their shared endpoint. A loop additionally allows the
first and last endpoints to coincide. Collinear backtracking is excluded.

`BoardWF` states distinct spots, valid edge endpoints, degree bounds, simple
edges, permitted contacts between edges and no passage through unrelated spots.

## Proved

In `Sprouts/Geometry.lean`:

- `onSegment_iff` and `onSegment_correct`: the determinant-and-box check is
  equivalent to the independent affine-parameter definition, including zero-length
  segments, reversed segments and both endpoints.
- `separated_sound`: the finite separating-axis certificate excludes every
  shared segment point, including tangencies and overlaps.
- `independent_rays_meet_only_at_origin` and
  `opposite_rays_meet_only_at_origin`: the allowed shared-endpoint certificates
  exclude overlap beyond that endpoint.

In `Sprouts/Rules.lean`, `Sprouts/Preservation.lean`, and `Sprouts/Termination.lean`:

- Insertion preserves all old spots/edges and adds exactly one spot and two edges.
- The exact degree update counts both occurrences of a repeated endpoint.
- A legal loop starts at a spot of degree at most one.
- Legal insertion preserves degree bounds; its new spot has degree two and is
  distinct from the old endpoints.
- `legal_insert_preserves_board`: legal insertion preserves the **entire**
  geometric `BoardWF` invariant. The two curve pieces are simple; every contact
  between them is the marker or the original loop endpoint. Old/new edge contacts
  are shared endpoints, and no edge passes through an unrelated old or new spot.
- Incidence sums equal twice the number of edges, and remaining lives equal
  `3 * spots - 2 * edges`.
- Each move consumes exactly one net life; a legal successor has at least one life.
- Every finite legal play starting with `n > 0` edgeless spots has at most `3*n-1`
  moves. `Play` requires legal moves only: intermediate well-formedness is derived
  from the initial board by `play_preserves_board`.
- There is no infinite sequence of legal moves from a well-formed, edgeless,
  nonempty starting board (`no_infinite_legal_play`).

In `Sprouts/Bounds.lean` and `Sprouts/Examples.lean`:

- For the supported starting sizes, every mathematical play has at most 17 moves,
  23 spots and 34 edges. Edgeless boards with distinct spots are well formed.
- Every intermediate difference/product/sum in the scalar geometry predicates
  fits signed 64-bit arithmetic when input coordinates are in `[0,256]`.
  This does not prove the bounds of all layout or handler computations.
- Concrete loop and distinct-endpoint moves satisfy `LegalMove`; their resulting
  boards satisfy the full invariant. These are witnesses that the specification
  admits the intended kinds of moves.

In `Sprouts/Cjr/Pure.lean`, `Predicates.lean`, and `ExportProof.lean`:

- Every scalar expression in the frontend has a terminating derivation in the
  existing CJR small-step semantics, on an arbitrary caller state, with no heap
  changes. Fuel existence, unique completed results and no stuck finite maximal
  executions follow.
- Capacity and turn/actor/revision tests match their independent arithmetic
  specifications.
- The actual exported capacity function matches `HasCapacity` on any well-formed
  board with existing endpoints (`exported_capacity_board_rule`), including the
  unchanged bounds of every unselected spot.
- The point-on-segment predicate matches affine geometry. Strict separation and
  shared-endpoint certificates have geometric soundness proofs.
- The actual argument-unpacking function bodies exported for all five scalar
  checks (capacity, permissions, point membership, strict separation and shared
  rays) have operational contracts, including their parameter wrappers.

`Audit.lean` audits every theorem in every imported `Sprouts` module, including
private/generated helper theorems. Its allowlist is `propext`, `Quot.sound` and
`Classical.choice`; project axioms and other dependencies fail the audit.

## Required proofs still open

- General soundness and completeness of the topological validator against
  `LegalMove`, including a precise correspondence between region/dart records and
  geometric drawings.
- Complete enumeration modulo equivalent strategic insertions, including all
  nested-region and enclosure cases.
- Layout termination/correctness and preservation of cyclic attachment order,
  exterior face and nesting under board rearrangement.
- Operational refinement of the CJR list/topology/enumeration/layout/record
  algorithms, their representation predicates and caller-heap framing.
- Correctness of the complete drawing-checker traversal and terminal/winner
  detection, beyond its proved scalar geometry primitives.
- General native integer bounds and submission-handler safety properties.

The production layout is checked by a second CJR traversal before it is displayed
or committed. That traversal checks shape, coordinate bounds, edge identities,
distinct spots, nondegenerate segments, avoidance of unrelated spots and permitted
segment contacts. The range scan rejects invalid coordinates before geometry
arithmetic. It is tested, but its complete operational proof is unfinished.

## Tested boundaries

Native Cangjie emission is not a verified compiler. Native execution is compared
with interpreter/reference tests. HTTP, SQLite, cryptographic randomness, browser
SVG rendering and rasterization are host boundaries. Polygonal drawings are the
geometric model; equivalence with arbitrary continuous plane curves is outside
the agreed scope.
