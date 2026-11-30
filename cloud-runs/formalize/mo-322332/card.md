# mo-322332: Planar arc on a topologically embedded sphere or disk in ℝ³

- Source: https://mathoverflow.net/questions/322332, Wlodek Kuperberg, 2019-02-03, score 13, 0 answers (dump row: `source_row.txt`). License CC BY-SA 4.0.
- File: `mo-322332.lean`, sha256 `1498ab9d107127f3862f3a04c7f9075182e8603583008afaacfbd742a1e4d05c`.
- Elaboration + lint: `elab.txt` (only message: the `sorry` warning; lint `ok: true`).
- Taken check: `taken.txt` (raw upstream 404, no PR title with mo-322332); absent from `../pr_title_ids.json`.

## Verbatim source (whole body, 680 chars, not cut)

> An arc is a set homeomorphic to the unit interval $[0,1]$; an arc in $\mathbb{R}^3$ is planar if it is contained in some plane.
>
> The following questions are motivated by Anton Petrunin's Disc bounded by a plane curve :
>
>  Question 1. Does every topologically embedded sphere in
>  $\mathbb{R}^3$ necessarily contain a planar arc?
>
> A negative answer to this question would immediately answer Anton's question in the negative as well.
>
>  Question 2. Does every topologically embedded disk in
>  $\mathbb{R}^3$ necessarily contain a planar arc?
>
> Remark. Obviously, a positive answer to Question 2 would imply the same for Question 1, but the converse is not obvious, perhaps not even true.

## Pre-checks

- Definite claim: *Question 1. Does every topologically embedded sphere in ℝ³ necessarily contain a planar arc?* (yes/no). Stated as the affirmative answer. Question 2 is a separate, stronger claim; one file holds one theorem, and Question 1 is the one the source ties to its motivation.
- Printed slip: no computable data; not applicable.
- Trivial: no. For smooth or polyhedral spheres a plane section gives an arc, but for wild embeddings a plane section can be totally disconnected, which is the point of the question.
- Degenerate objects: none. The sphere is the fixed standard S², the arc must be a genuine embedded interval (a point is not an arc), and v ≠ 0 makes the plane a genuine plane.

## Conventions (each also in the module docstring)

1. ℝ³ = `EuclideanSpace ℝ (Fin 3)`.
2. Topologically embedded sphere = `Set.range f` for `f : Metric.sphere 0 1 → ℝ³` with `Topology.IsEmbedding f`. No tameness is assumed, as the source says "topologically embedded".
3. Arc = `Set.range γ` for `γ : unitInterval → ℝ³` with `Topology.IsEmbedding γ` (the source's "set homeomorphic to [0,1]"), contained in the sphere's image.
4. Planar = contained in `{x | ⟪v, x⟫ = c}` for some v ≠ 0 and c (the source's "contained in some plane").

## Findings

None.
