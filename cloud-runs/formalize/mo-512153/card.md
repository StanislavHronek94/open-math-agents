# mo-512153: Continuous homomorphism from the real numbers to the group of diffeomorphisms

- Source: https://mathoverflow.net/questions/512153, Mauro Patrão, 2026-06-09, score 8, 0 answers (dump row: `source_row.txt`). License CC BY-SA 4.0.
- File: `mo-512153.lean`, sha256 `29644c2ea6ce416cdc17eaec8a27edfbaea76808ed2c8254f806511365bed7c1`.
- Elaboration + lint: `elab.txt` (only message: the `sorry` warning; lint `ok: true`).
- Taken check: `taken.txt` (raw upstream 404, no PR title with mo-512153); absent from `../pr_title_ids.json`.

## Verbatim source (whole body, 351 chars, not cut)

> It is a well known fact that every continuous homomorphism from the real numbers $\mathbb{R}$ to a Lie group $G$ is given by the flow of a smooth vector field.
>
> Is every continuous homomorphism from $\mathbb{R}$ to the group of diffeomorphisms of a compact smooth manifold $M$ with the compact open topology given by the flow of a smooth vector field?

## Pre-checks

- Definite claim: the second sentence (yes/no). Stated as the affirmative answer.
- Printed slip: no computable data; not applicable.
- Trivial: no. It needs an averaging/regularity argument; nothing in the definitions gives smoothness in t.
- Degenerate objects: n = 0 gives a finite discrete M; a jointly continuous flow is then constant in t on each point, and the conclusion holds. The empty manifold is harmless. Nothing to exclude.

## Conventions (each also in the module docstring)

1. Compact smooth manifold: `M : Type`, compact, Hausdorff, `ChartedSpace (EuclideanSpace ℝ (Fin n)) M`, `IsManifold (modelWithCornersSelf ..) ∞ M`. Without boundary. The source does not say; on a manifold with boundary, flows only exist for fields tangent to the boundary, so the boundaryless reading is the standard one.
2. Homomorphism ℝ → Diff(M): `φ : ℝ → M → M`, `φ 0 = id`, `φ (s+t) = φ s ∘ φ t`, each `φ t` smooth. Then `φ (-t)` is a smooth inverse, so each `φ t` is a diffeomorphism; no bundled `Diffeomorph` is needed.
3. Continuity for the compact-open topology = joint continuity of (t, x) ↦ φ t x. This is the exponential law for the locally compact Hausdorff space M. On the homeomorphism group of a compact Hausdorff space the compact-open topology is a group topology, so no separate condition on inverses is needed.
4. "Given by the flow of a smooth vector field" = (t, x) ↦ φ t x is C^∞ on ℝ × M. Equivalence: flows of smooth fields on compact manifolds are jointly smooth. Conversely a jointly smooth one-parameter group is the flow of X(x) = d/dt|₀ φ t x, by uniqueness of ODE solutions. This choice avoids integral-curve API in the statement.
5. Smooth = `((⊤ : ℕ∞) : WithTop ℕ∞)`, i.e. C^∞ (not analytic).

## Findings

HYPOTHESIS (from memory, not verified here): this is the Bochner–Montgomery theorem (1945): a continuous action of a Lie group by C^k diffeomorphisms is jointly C^k. If so, the answer is yes and `main` is a known result.
