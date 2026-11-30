# mo-120742: Growth of inner functions on the disk

- Source: https://mathoverflow.net/questions/120742, Yanqi QIU, 2013-02-04, score 3, 0 answer(s) (dump row: `source_row.txt`). License CC BY-SA 3.0 (per the dump's meta, post before 2018-05-02).
- File: `mo-120742.lean`, sha256 `6db0ed25a42c6152be8df6ce668820e591ef427350a7492638075331624c3654`.
- Elaboration + lint: `elab.txt` (only message: the `sorry` warning; lint `ok: true`).
- Taken check: `taken.txt` (raw upstream 404, no PR title with mo-120742); absent from the PR-title set as refreshed at 11:24 UTC.

## Verbatim source (whole body, 823 chars, not cut)

> Recall that an inner function on the disk $D$ is a bounded analytic function on $D$ having radial limits of modulus one almost everywhere. 
> 
> There has been many works on the growth of the inner functions. I wonder if the following question is known or not.
> 
> $\bf Question:$ Does there exists an inner function $\theta$ on $D$ such that $\theta(0) = 0$, and $$|\theta(w)|^2 \le 1 - (1-|w|^2)^{1/2}, \quad \forall w \in D \quad ?$$ (Or equivalently $$(1-|w|^2)^{1/2} \le 1-|\theta(w)|^2 \quad \forall w \in D.$$)
> 
> $\bf Remark:$ I know that quite a few works are of the following form: Estimate $$\Delta(r, \theta) : = 1-\int|\theta(re^{it})|^2 dm(e^{it}).$$ And it is known that there is inner function $\theta$ such that $$\Delta(r, \theta) \ge c(1-r^2)^{1/2}.$$ 
> 
> If you have related reference, thank you for telling me ^_^

## Pre-checks

- Definite claim: *Does there exists an inner function $\theta$ on $D$ such that $\theta(0) = 0$, and $|\theta(w)|^2 \le 1 - (1-|w|^2)^{1/2}$ for all $w \in D$?* (yes/no existence). Stated as the affirmative answer.
- Printed slip: hand check: θ(w) = w fails (with s = 1 − |w|², the inequality reads √s ≤ s, false for 0 < s < 1), so the statement is not satisfied by the obvious inner function. No further computation.
- Trivial: no.
- Degenerate objects: θ = 0 satisfies the inequality and θ(0) = 0 but is not inner (radial limits have modulus 0); the radial-limit clause excludes it. Constants of modulus 1 are inner but violate θ(0) = 0.

## Conventions (each also in the module docstring)

1. D = `Metric.ball (0 : ℂ) 1`; θ : ℂ → ℂ, only its values on D matter.
2. Inner (the source's own definition): analytic on D (`DifferentiableOn ℂ`), bounded on D, and for almost every t ∈ ℝ (Lebesgue) the radial limit lim_{r→1⁻} θ(r e^{it}) exists with modulus 1. Almost every t ∈ ℝ is the same as almost every point of the circle, by periodicity.
3. (1 − |w|²)^{1/2} = `Real.sqrt (1 - ‖w‖ ^ 2)`.

## Findings

None.
