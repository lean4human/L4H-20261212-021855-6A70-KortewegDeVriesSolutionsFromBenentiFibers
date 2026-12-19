import Mathlib
import Target

private noncomputable def dx6A70 (v : ℝ × ℝ → ℝ) (y : ℝ × ℝ) : ℝ :=
  deriv (fun x => v (y.1, x)) y.2

private noncomputable def dt6A70 (v : ℝ × ℝ → ℝ) (y : ℝ × ℝ) : ℝ :=
  deriv (fun t => v (t, y.2)) y.1

private lemma hasDerivAt_x_of_contDiffAt {v : ℝ × ℝ → ℝ} {y : ℝ × ℝ}
    (hv : ContDiffAt ℝ ⊤ v y) :
    HasDerivAt (fun x => v (y.1, x)) (fderiv ℝ v y (0, 1)) y.2 := by
  have h1 : HasFDerivAt v (fderiv ℝ v y) y :=
    (hv.differentiableAt (by simp)).hasFDerivAt
  have h2 : HasDerivAt (fun x : ℝ => (y.1, x)) ((0 : ℝ), (1 : ℝ)) y.2 :=
    (hasDerivAt_const y.2 y.1).prodMk (hasDerivAt_id y.2)
  exact h1.comp_hasDerivAt y.2 h2

private lemma hasDerivAt_t_of_contDiffAt {v : ℝ × ℝ → ℝ} {y : ℝ × ℝ}
    (hv : ContDiffAt ℝ ⊤ v y) :
    HasDerivAt (fun t => v (t, y.2)) (fderiv ℝ v y (1, 0)) y.1 := by
  have h1 : HasFDerivAt v (fderiv ℝ v y) y :=
    (hv.differentiableAt (by simp)).hasFDerivAt
  have h2 : HasDerivAt (fun t : ℝ => (t, y.2)) ((1 : ℝ), (0 : ℝ)) y.1 :=
    (hasDerivAt_id y.1).prodMk (hasDerivAt_const y.1 y.2)
  exact h1.comp_hasDerivAt y.1 h2

private lemma dx6A70_eq_fderiv {v : ℝ × ℝ → ℝ} {y : ℝ × ℝ}
    (hv : ContDiffAt ℝ ⊤ v y) :
    dx6A70 v y = fderiv ℝ v y (0, 1) :=
  (hasDerivAt_x_of_contDiffAt hv).deriv

private lemma dt6A70_eq_fderiv {v : ℝ × ℝ → ℝ} {y : ℝ × ℝ}
    (hv : ContDiffAt ℝ ⊤ v y) :
    dt6A70 v y = fderiv ℝ v y (1, 0) :=
  (hasDerivAt_t_of_contDiffAt hv).deriv

private lemma hasDerivAt_dx6A70 {v : ℝ × ℝ → ℝ} {D : Set (ℝ × ℝ)}
    (hD : IsOpen D) (hv : ContDiffOn ℝ ⊤ v D) {y : ℝ × ℝ} (hy : y ∈ D) :
    HasDerivAt (fun x => v (y.1, x)) (dx6A70 v y) y.2 := by
  have hca : ContDiffAt ℝ ⊤ v y := hv.contDiffAt (hD.mem_nhds hy)
  rw [dx6A70_eq_fderiv hca]
  exact hasDerivAt_x_of_contDiffAt hca

private lemma hasDerivAt_dt6A70 {v : ℝ × ℝ → ℝ} {D : Set (ℝ × ℝ)}
    (hD : IsOpen D) (hv : ContDiffOn ℝ ⊤ v D) {y : ℝ × ℝ} (hy : y ∈ D) :
    HasDerivAt (fun t => v (t, y.2)) (dt6A70 v y) y.1 := by
  have hca : ContDiffAt ℝ ⊤ v y := hv.contDiffAt (hD.mem_nhds hy)
  rw [dt6A70_eq_fderiv hca]
  exact hasDerivAt_t_of_contDiffAt hca

private lemma contDiffOn_dx6A70 {v : ℝ × ℝ → ℝ} {D : Set (ℝ × ℝ)}
    (hD : IsOpen D) (hv : ContDiffOn ℝ ⊤ v D) :
    ContDiffOn ℝ ⊤ (dx6A70 v) D := by
  have hf : ContDiffOn ℝ ⊤ (fderiv ℝ v) D := by
    intro y hy
    have hca : ContDiffAt ℝ ⊤ v y := hv.contDiffAt (hD.mem_nhds hy)
    exact (hca.fderiv_right (m := ⊤) (by simp)).contDiffWithinAt
  have hcomp : ContDiffOn ℝ ⊤ (fun y => fderiv ℝ v y (0, 1)) D :=
    (ContinuousLinearMap.apply ℝ ℝ ((0 : ℝ), (1 : ℝ))).contDiff.comp_contDiffOn hf
  exact hcomp.congr fun y hy => dx6A70_eq_fderiv (hv.contDiffAt (hD.mem_nhds hy))

private lemma contDiffOn_dt6A70 {v : ℝ × ℝ → ℝ} {D : Set (ℝ × ℝ)}
    (hD : IsOpen D) (hv : ContDiffOn ℝ ⊤ v D) :
    ContDiffOn ℝ ⊤ (dt6A70 v) D := by
  have hf : ContDiffOn ℝ ⊤ (fderiv ℝ v) D := by
    intro y hy
    have hca : ContDiffAt ℝ ⊤ v y := hv.contDiffAt (hD.mem_nhds hy)
    exact (hca.fderiv_right (m := ⊤) (by simp)).contDiffWithinAt
  have hcomp : ContDiffOn ℝ ⊤ (fun y => fderiv ℝ v y (1, 0)) D :=
    (ContinuousLinearMap.apply ℝ ℝ ((1 : ℝ), (0 : ℝ))).contDiff.comp_contDiffOn hf
  exact hcomp.congr fun y hy => dt6A70_eq_fderiv (hv.contDiffAt (hD.mem_nhds hy))

private lemma dt6A70_dx6A70_eq_dx6A70_dt6A70 {v : ℝ × ℝ → ℝ} {D : Set (ℝ × ℝ)}
    (hD : IsOpen D) (hv : ContDiffOn ℝ ⊤ v D) {y : ℝ × ℝ} (hy : y ∈ D) :
    dt6A70 (dx6A70 v) y = dx6A70 (dt6A70 v) y := by
  have hca : ContDiffAt ℝ ⊤ v y := hv.contDiffAt (hD.mem_nhds hy)
  have hDnhds : D ∈ nhds y := hD.mem_nhds hy
  have hdx_ev : dx6A70 v =ᶠ[nhds y] fun z => fderiv ℝ v z (0, 1) := by
    filter_upwards [hDnhds] with z hz
    exact dx6A70_eq_fderiv (hv.contDiffAt (hD.mem_nhds hz))
  have hdt_ev : dt6A70 v =ᶠ[nhds y] fun z => fderiv ℝ v z (1, 0) := by
    filter_upwards [hDnhds] with z hz
    exact dt6A70_eq_fderiv (hv.contDiffAt (hD.mem_nhds hz))
  have hfd_diff : DifferentiableAt ℝ (fderiv ℝ v) y :=
    (hca.fderiv_right (m := ⊤) (by simp)).differentiableAt (by simp)
  have h1 : dt6A70 (dx6A70 v) y = fderiv ℝ (fderiv ℝ v) y (1, 0) (0, 1) := by
    rw [dt6A70_eq_fderiv ((contDiffOn_dx6A70 hD hv).contDiffAt hDnhds)]
    rw [hdx_ev.fderiv_eq]
    have hc : HasFDerivAt (fun z => fderiv ℝ v z (0, 1))
        ((ContinuousLinearMap.apply ℝ ℝ ((0 : ℝ), (1 : ℝ))).comp (fderiv ℝ (fderiv ℝ v) y)) y :=
      (ContinuousLinearMap.apply ℝ ℝ ((0 : ℝ), (1 : ℝ))).hasFDerivAt.comp y hfd_diff.hasFDerivAt
    rw [hc.fderiv]
    rfl
  have h2 : dx6A70 (dt6A70 v) y = fderiv ℝ (fderiv ℝ v) y (0, 1) (1, 0) := by
    rw [dx6A70_eq_fderiv ((contDiffOn_dt6A70 hD hv).contDiffAt hDnhds)]
    rw [hdt_ev.fderiv_eq]
    have hc : HasFDerivAt (fun z => fderiv ℝ v z (1, 0))
        ((ContinuousLinearMap.apply ℝ ℝ ((1 : ℝ), (0 : ℝ))).comp (fderiv ℝ (fderiv ℝ v) y)) y :=
      (ContinuousLinearMap.apply ℝ ℝ ((1 : ℝ), (0 : ℝ))).hasFDerivAt.comp y hfd_diff.hasFDerivAt
    rw [hc.fderiv]
    rfl
  rw [h1, h2]
  exact hca.isSymmSndFDerivAt (by simp) ((1 : ℝ), (0 : ℝ)) ((0 : ℝ), (1 : ℝ))

private lemma dx6A70_congr {f g : ℝ × ℝ → ℝ} {D : Set (ℝ × ℝ)}
    (hD : IsOpen D) (hfg : ∀ y ∈ D, f y = g y) {y : ℝ × ℝ} (hy : y ∈ D) :
    dx6A70 f y = dx6A70 g y := by
  have hev : (fun x => f (y.1, x)) =ᶠ[nhds y.2] (fun x => g (y.1, x)) := by
    have hcont : Continuous (fun x : ℝ => (y.1, x)) := continuous_const.prodMk continuous_id
    filter_upwards [hcont.continuousAt.preimage_mem_nhds (hD.mem_nhds hy)] with x hx
    exact hfg (y.1, x) hx
  exact hev.deriv_eq

private lemma dt6A70_congr {f g : ℝ × ℝ → ℝ} {D : Set (ℝ × ℝ)}
    (hD : IsOpen D) (hfg : ∀ y ∈ D, f y = g y) {y : ℝ × ℝ} (hy : y ∈ D) :
    dt6A70 f y = dt6A70 g y := by
  have hev : (fun t => f (t, y.2)) =ᶠ[nhds y.1] (fun t => g (t, y.2)) := by
    have hcont : Continuous (fun t : ℝ => (t, y.2)) := continuous_id.prodMk continuous_const
    filter_upwards [hcont.continuousAt.preimage_mem_nhds (hD.mem_nhds hy)] with t ht
    exact hfg (t, y.2) ht
  exact hev.deriv_eq

private lemma hasDerivAt_prod4 {f : ℝ → ℝ × ℝ × ℝ × ℝ} {a b c d t : ℝ}
    (h1 : HasDerivAt (fun x => (f x).1) a t)
    (h2 : HasDerivAt (fun x => (f x).2.1) b t)
    (h3 : HasDerivAt (fun x => (f x).2.2.1) c t)
    (h4 : HasDerivAt (fun x => (f x).2.2.2) d t) :
    HasDerivAt f (a, b, c, d) t :=
  h1.prodMk (h2.prodMk (h3.prodMk h4))

theorem wishpool_solution : wishpool_target_prop := by
  intro c _hc _hdeg _hroots
  dsimp only
  set c1 := c.coeff 4
  set c2 := c.coeff 3
  set c3 := c.coeff 2
  set c4 := c.coeff 1
  set c5 := c.coeff 0
  set g1 : ℝ → ℝ → ℝ := fun w z =>
    w ^ 4 - 3 * w ^ 2 * z + z ^ 2 + c1 * (-w ^ 3 + 2 * w * z) + c2 * (w ^ 2 - z) - c3 * w + c4
  set g2 : ℝ → ℝ → ℝ := fun w z =>
    w ^ 3 * z - 2 * w * z ^ 2 + c1 * (-w ^ 2 * z + z ^ 2) + c2 * w * z - c3 * z + c5
  set H : ℝ × ℝ × ℝ × ℝ → ℝ := fun (w, z, p, q) => p * q + w * q ^ 2 / 2 + g1 w z
  set K : ℝ × ℝ × ℝ × ℝ → ℝ := fun (w, z, p, q) =>
    p ^ 2 / 2 + w * p * q + (w ^ 2 - z) * q ^ 2 / 2 + g2 w z
  set field : (ℝ × ℝ × ℝ × ℝ → ℝ) → ℝ × ℝ × ℝ × ℝ → ℝ × ℝ × ℝ × ℝ :=
    fun G (w, z, p, q) =>
      (deriv (fun r : ℝ => G (w, z, r, q)) p,
       deriv (fun r : ℝ => G (w, z, p, r)) q,
       -deriv (fun r : ℝ => G (r, z, p, q)) w,
       -deriv (fun r : ℝ => G (w, r, p, q)) z)
  have hfieldH : ∀ w z p q : ℝ,
      field H (w, z, p, q) =
        (q, p + w * q,
         -(q ^ 2 / 2 + 4 * w ^ 3 - 6 * w * z + c1 * (-3 * w ^ 2 + 2 * z) + 2 * c2 * w - c3),
         -(-3 * w ^ 2 + 2 * z + 2 * c1 * w - c2)) := by
    intro w z p q
    have d1 : HasDerivAt (fun r : ℝ => H (w, z, r, q)) q p := by
      have h := (((hasDerivAt_id p).mul_const q).add (hasDerivAt_const p (w * q ^ 2 / 2))).add
        (hasDerivAt_const p (g1 w z))
      exact (h.congr_deriv (by (try simp only [Nat.cast_ofNat, Nat.reduceSub, pow_one]); ring)).congr_of_eventuallyEq (Filter.Eventually.of_forall fun r => by dsimp only [H, K, g1, g2, id_eq, Pi.add_apply, Pi.sub_apply, Pi.neg_apply, Pi.mul_apply, Pi.div_apply, Pi.pow_apply]; try ring)
    have d2 : HasDerivAt (fun r : ℝ => H (w, z, p, r)) (p + w * q) q := by
      have h := (((hasDerivAt_id q).const_mul p).add
        ((((hasDerivAt_pow 2 q).const_mul w).div_const 2))).add (hasDerivAt_const q (g1 w z))
      exact (h.congr_deriv (by (try simp only [Nat.cast_ofNat, Nat.reduceSub, pow_one]); ring)).congr_of_eventuallyEq (Filter.Eventually.of_forall fun r => by dsimp only [H, K, g1, g2, id_eq, Pi.add_apply, Pi.sub_apply, Pi.neg_apply, Pi.mul_apply, Pi.div_apply, Pi.pow_apply]; try ring)
    have d3 : HasDerivAt (fun r : ℝ => H (r, z, p, q))
        (q ^ 2 / 2 + 4 * w ^ 3 - 6 * w * z + c1 * (-3 * w ^ 2 + 2 * z) + 2 * c2 * w - c3) w := by
      have hg : HasDerivAt (fun r : ℝ => g1 r z)
          (4 * w ^ 3 - 6 * w * z + c1 * (-3 * w ^ 2 + 2 * z) + 2 * c2 * w - c3) w := by
        have h := (((((((hasDerivAt_pow 4 w).sub (((hasDerivAt_pow 2 w).const_mul 3).mul_const z)).add
          (hasDerivAt_const w (z ^ 2))).add
          ((((hasDerivAt_pow 3 w).neg).add (((hasDerivAt_id w).const_mul 2).mul_const z)).const_mul c1)).add
          (((hasDerivAt_pow 2 w).sub (hasDerivAt_const w z)).const_mul c2)).sub
          ((hasDerivAt_id w).const_mul c3)).add (hasDerivAt_const w c4))
        exact (h.congr_deriv (by (try simp only [Nat.cast_ofNat, Nat.reduceSub, pow_one]); ring)).congr_of_eventuallyEq (Filter.Eventually.of_forall fun r => by dsimp only [H, K, g1, g2, id_eq, Pi.add_apply, Pi.sub_apply, Pi.neg_apply, Pi.mul_apply, Pi.div_apply, Pi.pow_apply]; try ring)
      have h := ((hasDerivAt_const w (p * q)).add (((hasDerivAt_id w).mul_const (q ^ 2)).div_const 2)).add hg
      exact (h.congr_deriv (by (try simp only [Nat.cast_ofNat, Nat.reduceSub, pow_one]); ring)).congr_of_eventuallyEq (Filter.Eventually.of_forall fun r => by dsimp only [H, K, g1, g2, id_eq, Pi.add_apply, Pi.sub_apply, Pi.neg_apply, Pi.mul_apply, Pi.div_apply, Pi.pow_apply]; try ring)
    have d4 : HasDerivAt (fun r : ℝ => H (w, r, p, q))
        (-3 * w ^ 2 + 2 * z + 2 * c1 * w - c2) z := by
      have hg : HasDerivAt (fun r : ℝ => g1 w r)
          (-3 * w ^ 2 + 2 * z + 2 * c1 * w - c2) z := by
        have h := (((((((hasDerivAt_const z (w ^ 4)).sub ((hasDerivAt_id z).const_mul (3 * w ^ 2))).add
          (hasDerivAt_pow 2 z)).add
          (((hasDerivAt_const z (-w ^ 3)).add ((hasDerivAt_id z).const_mul (2 * w))).const_mul c1)).add
          (((hasDerivAt_const z (w ^ 2)).sub (hasDerivAt_id z)).const_mul c2)).sub
          (hasDerivAt_const z (c3 * w))).add (hasDerivAt_const z c4))
        exact (h.congr_deriv (by (try simp only [Nat.cast_ofNat, Nat.reduceSub, pow_one]); ring)).congr_of_eventuallyEq (Filter.Eventually.of_forall fun r => by dsimp only [H, K, g1, g2, id_eq, Pi.add_apply, Pi.sub_apply, Pi.neg_apply, Pi.mul_apply, Pi.div_apply, Pi.pow_apply]; try ring)
      have h := ((hasDerivAt_const z (p * q)).add (hasDerivAt_const z (w * q ^ 2 / 2))).add hg
      exact (h.congr_deriv (by (try simp only [Nat.cast_ofNat, Nat.reduceSub, pow_one]); ring)).congr_of_eventuallyEq (Filter.Eventually.of_forall fun r => by dsimp only [H, K, g1, g2, id_eq, Pi.add_apply, Pi.sub_apply, Pi.neg_apply, Pi.mul_apply, Pi.div_apply, Pi.pow_apply]; try ring)
    simp only [field, d1.deriv, d2.deriv, d3.deriv, d4.deriv]
  have hfieldK : ∀ w z p q : ℝ,
      field K (w, z, p, q) =
        (p + w * q, w * p + (w ^ 2 - z) * q,
         -(p * q + w * q ^ 2 + 3 * w ^ 2 * z - 2 * z ^ 2 + c1 * (-2 * w * z) + c2 * z),
         -(-q ^ 2 / 2 + w ^ 3 - 4 * w * z + c1 * (-w ^ 2 + 2 * z) + c2 * w - c3)) := by
    intro w z p q
    have d1 : HasDerivAt (fun r : ℝ => K (w, z, r, q)) (p + w * q) p := by
      have h := ((((hasDerivAt_pow 2 p).div_const 2).add
        (((hasDerivAt_id p).const_mul w).mul_const q)).add
        (hasDerivAt_const p ((w ^ 2 - z) * q ^ 2 / 2))).add (hasDerivAt_const p (g2 w z))
      exact (h.congr_deriv (by (try simp only [Nat.cast_ofNat, Nat.reduceSub, pow_one]); ring)).congr_of_eventuallyEq (Filter.Eventually.of_forall fun r => by dsimp only [H, K, g1, g2, id_eq, Pi.add_apply, Pi.sub_apply, Pi.neg_apply, Pi.mul_apply, Pi.div_apply, Pi.pow_apply]; try ring)
    have d2 : HasDerivAt (fun r : ℝ => K (w, z, p, r)) (w * p + (w ^ 2 - z) * q) q := by
      have h := (((hasDerivAt_const q (p ^ 2 / 2)).add
        ((hasDerivAt_id q).const_mul (w * p))).add
        (((hasDerivAt_pow 2 q).const_mul (w ^ 2 - z)).div_const 2)).add
        (hasDerivAt_const q (g2 w z))
      exact (h.congr_deriv (by (try simp only [Nat.cast_ofNat, Nat.reduceSub, pow_one]); ring)).congr_of_eventuallyEq (Filter.Eventually.of_forall fun r => by dsimp only [H, K, g1, g2, id_eq, Pi.add_apply, Pi.sub_apply, Pi.neg_apply, Pi.mul_apply, Pi.div_apply, Pi.pow_apply]; try ring)
    have d3 : HasDerivAt (fun r : ℝ => K (r, z, p, q))
        (p * q + w * q ^ 2 + 3 * w ^ 2 * z - 2 * z ^ 2 + c1 * (-2 * w * z) + c2 * z) w := by
      have hg : HasDerivAt (fun r : ℝ => g2 r z)
          (3 * w ^ 2 * z - 2 * z ^ 2 + c1 * (-2 * w * z) + c2 * z) w := by
        have h := ((((((hasDerivAt_pow 3 w).mul_const z).sub
          (((hasDerivAt_id w).const_mul 2).mul_const (z ^ 2))).add
          ((((hasDerivAt_pow 2 w).neg.mul_const z).add (hasDerivAt_const w (z ^ 2))).const_mul c1)).add
          (((hasDerivAt_id w).const_mul c2).mul_const z)).sub
          (hasDerivAt_const w (c3 * z))).add (hasDerivAt_const w c5)
        exact (h.congr_deriv (by (try simp only [Nat.cast_ofNat, Nat.reduceSub, pow_one]); ring)).congr_of_eventuallyEq (Filter.Eventually.of_forall fun r => by dsimp only [H, K, g1, g2, id_eq, Pi.add_apply, Pi.sub_apply, Pi.neg_apply, Pi.mul_apply, Pi.div_apply, Pi.pow_apply]; try ring)
      have h := (((hasDerivAt_const w (p ^ 2 / 2)).add
        (((hasDerivAt_id w).mul_const p).mul_const q)).add
        ((((hasDerivAt_pow 2 w).sub (hasDerivAt_const w z)).mul_const (q ^ 2)).div_const 2)).add hg
      exact (h.congr_deriv (by (try simp only [Nat.cast_ofNat, Nat.reduceSub, pow_one]); ring)).congr_of_eventuallyEq (Filter.Eventually.of_forall fun r => by dsimp only [H, K, g1, g2, id_eq, Pi.add_apply, Pi.sub_apply, Pi.neg_apply, Pi.mul_apply, Pi.div_apply, Pi.pow_apply]; try ring)
    have d4 : HasDerivAt (fun r : ℝ => K (w, r, p, q))
        (-q ^ 2 / 2 + w ^ 3 - 4 * w * z + c1 * (-w ^ 2 + 2 * z) + c2 * w - c3) z := by
      have hg : HasDerivAt (fun r : ℝ => g2 w r)
          (w ^ 3 - 4 * w * z + c1 * (-w ^ 2 + 2 * z) + c2 * w - c3) z := by
        have h := ((((((hasDerivAt_id z).const_mul (w ^ 3)).sub
          ((hasDerivAt_pow 2 z).const_mul (2 * w))).add
          ((((hasDerivAt_id z).const_mul (-w ^ 2)).add (hasDerivAt_pow 2 z)).const_mul c1)).add
          ((hasDerivAt_id z).const_mul (c2 * w))).sub
          ((hasDerivAt_id z).const_mul c3)).add (hasDerivAt_const z c5)
        exact (h.congr_deriv (by (try simp only [Nat.cast_ofNat, Nat.reduceSub, pow_one]); ring)).congr_of_eventuallyEq (Filter.Eventually.of_forall fun r => by dsimp only [H, K, g1, g2, id_eq, Pi.add_apply, Pi.sub_apply, Pi.neg_apply, Pi.mul_apply, Pi.div_apply, Pi.pow_apply]; try ring)
      have h := (((hasDerivAt_const z (p ^ 2 / 2)).add
        (hasDerivAt_const z (w * p * q))).add
        ((((hasDerivAt_const z (w ^ 2)).sub (hasDerivAt_id z)).mul_const (q ^ 2)).div_const 2)).add hg
      exact (h.congr_deriv (by (try simp only [Nat.cast_ofNat, Nat.reduceSub, pow_one]); ring)).congr_of_eventuallyEq (Filter.Eventually.of_forall fun r => by dsimp only [H, K, g1, g2, id_eq, Pi.add_apply, Pi.sub_apply, Pi.neg_apply, Pi.mul_apply, Pi.div_apply, Pi.pow_apply]; try ring)
    simp only [field, d1.deriv, d2.deriv, d3.deriv, d4.deriv]
  intro h f regular realRegion _hreg D hD _hDne u hu
  set W : ℝ × ℝ → ℝ := fun y => (u y + c1) / 2
  set Z : ℝ × ℝ → ℝ := fun y => (3 * (W y) ^ 2 - 2 * c1 * W y + c2 - dx6A70 (dx6A70 W) y) / 2
  set fromJet : ℝ × ℝ → ℝ × ℝ × ℝ × ℝ := fun y => (W y, Z y, dx6A70 Z y - W y * dx6A70 W y, dx6A70 W y)
  have hW_cd : ContDiffOn ℝ ⊤ W D := (hu.add contDiffOn_const).div_const 2
  have hdxW_cd : ContDiffOn ℝ ⊤ (dx6A70 W) D := contDiffOn_dx6A70 hD hW_cd
  have hdxxW_cd : ContDiffOn ℝ ⊤ (dx6A70 (dx6A70 W)) D := contDiffOn_dx6A70 hD hdxW_cd
  have hZ_cd : ContDiffOn ℝ ⊤ Z D :=
    (((((contDiffOn_const.mul (hW_cd.pow 2)).sub (contDiffOn_const.mul hW_cd)).add contDiffOn_const).sub
      hdxxW_cd).div_const 2)
  have hdxZ_cd : ContDiffOn ℝ ⊤ (dx6A70 Z) D := contDiffOn_dx6A70 hD hZ_cd
  have hP_cd : ContDiffOn ℝ ⊤ (fun y => dx6A70 Z y - W y * dx6A70 W y) D :=
    hdxZ_cd.sub (hW_cd.mul hdxW_cd)
  constructor
  · rintro ⟨phase, hphase_cd, hphase⟩
    set w : ℝ × ℝ → ℝ := fun y => (phase y).1
    set z : ℝ × ℝ → ℝ := fun y => (phase y).2.1
    set p : ℝ × ℝ → ℝ := fun y => (phase y).2.2.1
    set q : ℝ × ℝ → ℝ := fun y => (phase y).2.2.2
    have hW_eq : ∀ y ∈ D, W y = w y := by
      intro y hy
      have hu_eq := (hphase y hy).2.2.2.2
      change (u y + c1) / 2 = (phase y).1
      linarith
    have hdx_w : ∀ y ∈ D, dx6A70 w y = q y := by
      intro y hy
      have hx := (hphase y hy).2.2.1
      have h1 : HasDerivAt (fun x => (phase (y.1, x)).1) (field H (phase y)).1 y.2 :=
        (ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ × ℝ)).hasFDerivAt.comp_hasDerivAt y.2 hx
      rw [dx6A70, h1.deriv]
      rw [show phase y = (w y, z y, p y, q y) from rfl, hfieldH]
    have hdx_z : ∀ y ∈ D, dx6A70 z y = p y + w y * q y := by
      intro y hy
      have hx := (hphase y hy).2.2.1
      have h1 : HasDerivAt (fun x => (phase (y.1, x)).2.1) (field H (phase y)).2.1 y.2 :=
        ((ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)).comp
          (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ × ℝ))).hasFDerivAt.comp_hasDerivAt y.2 hx
      rw [dx6A70, h1.deriv]
      rw [show phase y = (w y, z y, p y, q y) from rfl, hfieldH]
    have hdx_p : ∀ y ∈ D, dx6A70 p y =
        -((q y) ^ 2 / 2 + 4 * (w y) ^ 3 - 6 * w y * z y +
          c1 * (-3 * (w y) ^ 2 + 2 * z y) + 2 * c2 * w y - c3) := by
      intro y hy
      have hx := (hphase y hy).2.2.1
      have h1 : HasDerivAt (fun x => (phase (y.1, x)).2.2.1) (field H (phase y)).2.2.1 y.2 :=
        ((ContinuousLinearMap.fst ℝ ℝ ℝ).comp
          ((ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ)).comp
            (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ × ℝ)))).hasFDerivAt.comp_hasDerivAt y.2 hx
      rw [dx6A70, h1.deriv]
      rw [show phase y = (w y, z y, p y, q y) from rfl, hfieldH]
    have hdx_q : ∀ y ∈ D, dx6A70 q y = -(-3 * (w y) ^ 2 + 2 * z y + 2 * c1 * w y - c2) := by
      intro y hy
      have hx := (hphase y hy).2.2.1
      have h1 : HasDerivAt (fun x => (phase (y.1, x)).2.2.2) (field H (phase y)).2.2.2 y.2 :=
        ((ContinuousLinearMap.snd ℝ ℝ ℝ).comp
          ((ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ)).comp
            (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ × ℝ)))).hasFDerivAt.comp_hasDerivAt y.2 hx
      rw [dx6A70, h1.deriv]
      rw [show phase y = (w y, z y, p y, q y) from rfl, hfieldH]
    have hdxW_eq : ∀ y ∈ D, dx6A70 W y = q y := by
      intro y hy
      rw [dx6A70_congr hD hW_eq hy, hdx_w y hy]
    have hdxxW_eq : ∀ y ∈ D, dx6A70 (dx6A70 W) y = 3 * (w y) ^ 2 - 2 * z y - 2 * c1 * w y + c2 := by
      intro y hy
      rw [dx6A70_congr hD hdxW_eq hy, hdx_q y hy]
      ring
    have hZ_eq : ∀ y ∈ D, Z y = z y := by
      intro y hy
      change (3 * (W y) ^ 2 - 2 * c1 * W y + c2 - dx6A70 (dx6A70 W) y) / 2 = z y
      rw [hW_eq y hy, hdxxW_eq y hy]
      ring
    have hdxZ_eq : ∀ y ∈ D, dx6A70 Z y = p y + w y * q y := by
      intro y hy
      rw [dx6A70_congr hD hZ_eq hy, hdx_z y hy]
    have hjet_eq : ∀ y ∈ D, fromJet y = phase y := by
      intro y hy
      have hp_eq : dx6A70 Z y - W y * dx6A70 W y = p y := by
        rw [hdxZ_eq y hy, hW_eq y hy, hdxW_eq y hy]; ring
      show (W y, Z y, dx6A70 Z y - W y * dx6A70 W y, dx6A70 W y) = (w y, z y, p y, q y)
      rw [hp_eq, hW_eq y hy, hZ_eq y hy, hdxW_eq y hy]
    intro y hy
    refine ⟨?_, ?_, ?_, ?_⟩
    · change (H (fromJet y), -K (fromJet y)) = (h, f)
      rw [hjet_eq y hy]
      exact (hphase y hy).1
    · change (0 ≤ (fromJet y).1 ^ 2 - 4 * (fromJet y).2.1 ↔ realRegion = true)
      rw [hjet_eq y hy]
      exact (hphase y hy).2.1
    · have hdt_w : dt6A70 w y = p y + w y * q y - (c1 / 2) * q y := by
        have ht := (hphase y hy).2.2.2.1
        have h1 : HasDerivAt (fun t => (phase (t, y.2)).1)
            ((field K (phase y) - (c1 / 2) • field H (phase y)).1) y.1 :=
          (ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ × ℝ)).hasFDerivAt.comp_hasDerivAt y.1 ht
        rw [dt6A70, h1.deriv]
        rw [show phase y = (w y, z y, p y, q y) from rfl, hfieldK, hfieldH]
        simp only [Prod.fst_sub, Prod.smul_fst, smul_eq_mul]
      have hdt_u : dt6A70 u y = 2 * dt6A70 w y := by
        have hcongr : dt6A70 u y = dt6A70 (fun s => 2 * w s - c1) y :=
          dt6A70_congr hD (fun s hs => (hphase s hs).2.2.2.2) hy
        rw [hcongr]
        have hw_cd : ContDiffOn ℝ ⊤ w D :=
          (ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ × ℝ)).contDiff.comp_contDiffOn hphase_cd
        have hd := ((hasDerivAt_dt6A70 hD hw_cd hy).const_mul 2).sub (hasDerivAt_const y.1 c1)
        exact hd.deriv.trans (by ring)
      have hdx_u : dx6A70 u y = 2 * q y := by
        have hcongr : dx6A70 u y = dx6A70 (fun s => 2 * w s - c1) y :=
          dx6A70_congr hD (fun s hs => (hphase s hs).2.2.2.2) hy
        rw [hcongr]
        have hw_cd : ContDiffOn ℝ ⊤ w D :=
          (ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ × ℝ)).contDiff.comp_contDiffOn hphase_cd
        have hd := ((hasDerivAt_dx6A70 hD hw_cd hy).const_mul 2).sub (hasDerivAt_const y.2 c1)
        have hd' : dx6A70 (fun s => 2 * w s - c1) y = 2 * dx6A70 w y := by
          exact hd.deriv.trans (by ring)
        rw [hd', hdx_w y hy]
      have hdxx_u : ∀ s ∈ D, dx6A70 (dx6A70 u) s = 2 * dx6A70 (dx6A70 W) s := by
        intro s hs
        have h1 : ∀ t ∈ D, dx6A70 u t = 2 * dx6A70 W t := by
          intro t ht
          have ht1 : dx6A70 u t = dx6A70 (fun r => 2 * w r - c1) t :=
            dx6A70_congr hD (fun r hr => (hphase r hr).2.2.2.2) ht
          rw [ht1]
          have hw_cd : ContDiffOn ℝ ⊤ w D :=
            (ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ × ℝ)).contDiff.comp_contDiffOn hphase_cd
          have hd := ((hasDerivAt_dx6A70 hD hw_cd ht).const_mul 2).sub (hasDerivAt_const t.2 c1)
          have hd' : dx6A70 (fun r => 2 * w r - c1) t = 2 * dx6A70 w t := by
            exact hd.deriv.trans (by ring)
          rw [hd', hdx_w t ht, hdxW_eq t ht]
        rw [dx6A70_congr hD h1 hs]
        have hd := (hasDerivAt_dx6A70 hD hdxW_cd hs).const_mul 2
        exact hd.deriv.trans (by ring)
      have hdxxx_u : dx6A70 (dx6A70 (dx6A70 u)) y =
          2 * (6 * w y * q y - 2 * (p y + w y * q y) - 2 * c1 * q y) := by
        rw [dx6A70_congr hD hdxx_u hy]
        have hcongr2 : dx6A70 (fun s => 2 * dx6A70 (dx6A70 W) s) y =
            dx6A70 (fun s => 2 * (3 * (w s) ^ 2 - 2 * z s - 2 * c1 * w s + c2)) y :=
          dx6A70_congr hD (fun s hs => by rw [hdxxW_eq s hs]) hy
        rw [hcongr2]
        have hw_cd : ContDiffOn ℝ ⊤ w D :=
          (ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ × ℝ)).contDiff.comp_contDiffOn hphase_cd
        have hz_cd : ContDiffOn ℝ ⊤ z D :=
          ((ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)).comp
            (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ × ℝ))).contDiff.comp_contDiffOn hphase_cd
        have hdw := hasDerivAt_dx6A70 hD hw_cd hy
        have hdz := hasDerivAt_dx6A70 hD hz_cd hy
        have hd := (((((hdw.pow 2).const_mul 3).sub (hdz.const_mul 2)).sub
          (hdw.const_mul (2 * c1))).add (hasDerivAt_const y.2 c2)).const_mul 2
        have hd' : dx6A70 (fun s => 2 * (3 * (w s) ^ 2 - 2 * z s - 2 * c1 * w s + c2)) y =
            2 * (3 * (2 * w y ^ (2 - 1) * dx6A70 w y) - 2 * dx6A70 z y - 2 * c1 * dx6A70 w y + 0) :=
          hd.deriv
        rw [hd', hdx_w y hy, hdx_z y hy]
        ring
      change dt6A70 u y = -(dx6A70 (dx6A70 (dx6A70 u)) y) / 2 + 3 / 2 * u y * dx6A70 u y
      rw [hdt_u, hdt_w, hdxxx_u, hdx_u, (hphase y hy).2.2.2.2]
      ring
    · change dx6A70 (dx6A70 Z) y =
        (dx6A70 W y) ^ 2 / 2 - (W y) ^ 3 + 4 * W y * Z y +
          c1 * (W y) ^ 2 - 2 * c1 * Z y - c2 * W y + c3
      rw [dx6A70_congr hD hdxZ_eq hy]
      have hw_cd : ContDiffOn ℝ ⊤ w D :=
        (ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ × ℝ)).contDiff.comp_contDiffOn hphase_cd
      have hp_cd : ContDiffOn ℝ ⊤ p D :=
        ((ContinuousLinearMap.fst ℝ ℝ ℝ).comp
          ((ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ)).comp
            (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ × ℝ)))).contDiff.comp_contDiffOn hphase_cd
      have hq_cd : ContDiffOn ℝ ⊤ q D :=
        ((ContinuousLinearMap.snd ℝ ℝ ℝ).comp
          ((ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ)).comp
            (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ × ℝ)))).contDiff.comp_contDiffOn hphase_cd
      have hdp := hasDerivAt_dx6A70 hD hp_cd hy
      have hdw := hasDerivAt_dx6A70 hD hw_cd hy
      have hdq := hasDerivAt_dx6A70 hD hq_cd hy
      have hd := hdp.add (hdw.mul hdq)
      have hd' : dx6A70 (fun s => p s + w s * q s) y =
          dx6A70 p y + (dx6A70 w y * q y + w y * dx6A70 q y) := hd.deriv
      rw [hd', hdx_p y hy, hdx_w y hy, hdx_q y hy, hW_eq y hy, hZ_eq y hy, hdxW_eq y hy]
      ring
  · intro hrhs
    refine ⟨fromJet, ?_, ?_⟩
    · exact hW_cd.prodMk (hZ_cd.prodMk (hP_cd.prodMk hdxW_cd))
    · have hdx_u_eq : ∀ y ∈ D, dx6A70 u y = 2 * dx6A70 W y := by
        intro y hy
        have h1 : ∀ s ∈ D, u s = 2 * W s - c1 := fun s _ => by show u s = 2 * ((u s + c1) / 2) - c1; ring
        rw [dx6A70_congr hD h1 hy]
        have hd := ((hasDerivAt_dx6A70 hD hW_cd hy).const_mul 2).sub (hasDerivAt_const y.2 c1)
        exact hd.deriv.trans (by ring)
      have hdxx_u_eq : ∀ y ∈ D, dx6A70 (dx6A70 u) y = 2 * dx6A70 (dx6A70 W) y := by
        intro y hy
        rw [dx6A70_congr hD hdx_u_eq hy]
        have hd := (hasDerivAt_dx6A70 hD hdxW_cd hy).const_mul 2
        exact hd.deriv.trans (by ring)
      have hdxxx_u_eq : ∀ y ∈ D, dx6A70 (dx6A70 (dx6A70 u)) y = 2 * dx6A70 (dx6A70 (dx6A70 W)) y := by
        intro y hy
        rw [dx6A70_congr hD hdxx_u_eq hy]
        have hd := (hasDerivAt_dx6A70 hD hdxxW_cd hy).const_mul 2
        exact hd.deriv.trans (by ring)
      have hdxZ_formula : ∀ y ∈ D,
          dx6A70 Z y = 3 * W y * dx6A70 W y - c1 * dx6A70 W y - dx6A70 (dx6A70 (dx6A70 W)) y / 2 := by
        intro y hy
        have hdw := hasDerivAt_dx6A70 hD hW_cd hy
        have hdxxw := hasDerivAt_dx6A70 hD hdxxW_cd hy
        have hd := (((((hdw.pow 2).const_mul 3).sub (hdw.const_mul (2 * c1))).add
          (hasDerivAt_const y.2 c2)).sub hdxxw).div_const 2
        have hd' : dx6A70 Z y =
            (3 * (2 * W y ^ (2 - 1) * dx6A70 W y) - 2 * c1 * dx6A70 W y + 0 -
              dx6A70 (dx6A70 (dx6A70 W)) y) / 2 := hd.deriv
        rw [hd']; ring
      have hdtW_eq : ∀ y ∈ D, dt6A70 W y = dx6A70 Z y - (c1 / 2) * dx6A70 W y := by
        intro y hy
        have hdu := (hrhs y hy).2.2.1
        change dt6A70 u y = -(dx6A70 (dx6A70 (dx6A70 u)) y) / 2 + 3 / 2 * u y * dx6A70 u y at hdu
        have hdtW : dt6A70 W y = dt6A70 u y / 2 := by
          have hd := ((hasDerivAt_dt6A70 hD hu hy).add (hasDerivAt_const y.1 c1)).div_const 2
          exact hd.deriv.trans (by ring)
        rw [hdtW, hdu, hdxxx_u_eq y hy, hdx_u_eq y hy, hdxZ_formula y hy]
        have huW : u y = 2 * W y - c1 := by show u y = 2 * ((u y + c1) / 2) - c1; ring
        rw [huW]; ring
      have hdtdxW_eq : ∀ y ∈ D,
          dt6A70 (dx6A70 W) y =
            (dx6A70 W y) ^ 2 / 2 - (W y) ^ 3 + 4 * W y * Z y +
              c1 * (W y) ^ 2 - 2 * c1 * Z y - c2 * W y + c3 -
              (c1 / 2) * (3 * (W y) ^ 2 - 2 * c1 * W y + c2 - 2 * Z y) := by
        intro y hy
        rw [dt6A70_dx6A70_eq_dx6A70_dt6A70 hD hW_cd hy]
        rw [dx6A70_congr hD hdtW_eq hy]
        have hd := (hasDerivAt_dx6A70 hD hdxZ_cd hy).sub
          ((hasDerivAt_dx6A70 hD hdxW_cd hy).const_mul (c1 / 2))
        have hd' : dx6A70 (fun s => dx6A70 Z s - c1 / 2 * dx6A70 W s) y =
            dx6A70 (dx6A70 Z) y - c1 / 2 * dx6A70 (dx6A70 W) y := hd.deriv
        have h4 : dx6A70 (dx6A70 Z) y =
            (dx6A70 W y) ^ 2 / 2 - (W y) ^ 3 + 4 * W y * Z y +
              c1 * (W y) ^ 2 - 2 * c1 * Z y - c2 * W y + c3 := (hrhs y hy).2.2.2
        have hZdef : dx6A70 (dx6A70 W) y = 3 * (W y) ^ 2 - 2 * c1 * W y + c2 - 2 * Z y := by
          have : Z y = (3 * (W y) ^ 2 - 2 * c1 * W y + c2 - dx6A70 (dx6A70 W) y) / 2 := rfl
          linarith
        rw [hd', h4, hZdef]
      have hdtZ_eq : ∀ y ∈ D,
          dt6A70 Z y =
            W y * (dx6A70 Z y - W y * dx6A70 W y) + ((W y) ^ 2 - Z y) * dx6A70 W y -
              (c1 / 2) * dx6A70 Z y := by
        intro y hy
        have hdw_t := hasDerivAt_dt6A70 hD hW_cd hy
        have hdxxw_t := hasDerivAt_dt6A70 hD hdxxW_cd hy
        have hd := (((((hdw_t.pow 2).const_mul 3).sub (hdw_t.const_mul (2 * c1))).add
          (hasDerivAt_const y.1 c2)).sub hdxxw_t).div_const 2
        have hdtZ : dt6A70 Z y =
            (3 * (2 * W y ^ (2 - 1) * dt6A70 W y) - 2 * c1 * dt6A70 W y + 0 -
              dt6A70 (dx6A70 (dx6A70 W)) y) / 2 := hd.deriv
        have hschwarz : dt6A70 (dx6A70 (dx6A70 W)) y = dx6A70 (dt6A70 (dx6A70 W)) y :=
          dt6A70_dx6A70_eq_dx6A70_dt6A70 hD hdxW_cd hy
        rw [dx6A70_congr hD hdtdxW_eq hy] at hschwarz
        have hdw := hasDerivAt_dx6A70 hD hW_cd hy
        have hdz := hasDerivAt_dx6A70 hD hZ_cd hy
        have hdxw := hasDerivAt_dx6A70 hD hdxW_cd hy
        have hRHS_d : HasDerivAt (fun x =>
            (dx6A70 W (y.1, x)) ^ 2 / 2 - (W (y.1, x)) ^ 3 + 4 * W (y.1, x) * Z (y.1, x) +
              c1 * (W (y.1, x)) ^ 2 - 2 * c1 * Z (y.1, x) - c2 * W (y.1, x) + c3 -
              (c1 / 2) * (3 * (W (y.1, x)) ^ 2 - 2 * c1 * W (y.1, x) + c2 - 2 * Z (y.1, x)))
            (dx6A70 W y * dx6A70 (dx6A70 W) y - 3 * (W y) ^ 2 * dx6A70 W y +
              4 * (dx6A70 W y * Z y + W y * dx6A70 Z y) +
              2 * c1 * W y * dx6A70 W y - 2 * c1 * dx6A70 Z y - c2 * dx6A70 W y -
              (c1 / 2) * (6 * W y * dx6A70 W y - 2 * c1 * dx6A70 W y - 2 * dx6A70 Z y)) y.2 := by
          have h1 := (((((((((hdxw.pow 2).div_const 2).sub (hdw.pow 3)).add
            ((hdw.const_mul 4).mul hdz)).add ((hdw.pow 2).const_mul c1)).sub
            (hdz.const_mul (2 * c1))).sub (hdw.const_mul c2)).add
            (hasDerivAt_const y.2 c3)).sub
            ((((((hdw.pow 2).const_mul 3).sub (hdw.const_mul (2 * c1))).add
              (hasDerivAt_const y.2 c2)).sub (hdz.const_mul 2)).const_mul (c1 / 2)))
          exact (h1.congr_deriv (by (try simp only [Nat.cast_ofNat, Nat.reduceSub, pow_one]); ring)).congr_of_eventuallyEq (Filter.Eventually.of_forall fun x => by dsimp only [Pi.add_apply, Pi.sub_apply, Pi.mul_apply, Pi.div_apply, Pi.pow_apply]; try ring)
        have hZdef : dx6A70 (dx6A70 W) y = 3 * (W y) ^ 2 - 2 * c1 * W y + c2 - 2 * Z y := by
          have : Z y = (3 * (W y) ^ 2 - 2 * c1 * W y + c2 - dx6A70 (dx6A70 W) y) / 2 := rfl
          linarith
        rw [hdtZ, hschwarz, show dx6A70 (fun s => (dx6A70 W s) ^ 2 / 2 - (W s) ^ 3 + 4 * W s * Z s +
              c1 * (W s) ^ 2 - 2 * c1 * Z s - c2 * W s + c3 -
              (c1 / 2) * (3 * (W s) ^ 2 - 2 * c1 * W s + c2 - 2 * Z s)) y = _ from hRHS_d.deriv,
            hdtW_eq y hy, hZdef]
        ring
      have hdxP_eq : ∀ y ∈ D,
          dx6A70 (fun s => dx6A70 Z s - W s * dx6A70 W s) y =
            -((dx6A70 W y) ^ 2 / 2 + 4 * (W y) ^ 3 - 6 * W y * Z y +
              c1 * (-3 * (W y) ^ 2 + 2 * Z y) + 2 * c2 * W y - c3) := by
        intro y hy
        have hd := (hasDerivAt_dx6A70 hD hdxZ_cd hy).sub
          ((hasDerivAt_dx6A70 hD hW_cd hy).mul (hasDerivAt_dx6A70 hD hdxW_cd hy))
        have hd' : dx6A70 (fun s => dx6A70 Z s - W s * dx6A70 W s) y =
            dx6A70 (dx6A70 Z) y - (dx6A70 W y * dx6A70 W y + W y * dx6A70 (dx6A70 W) y) := hd.deriv
        have h4 : dx6A70 (dx6A70 Z) y =
            (dx6A70 W y) ^ 2 / 2 - (W y) ^ 3 + 4 * W y * Z y +
              c1 * (W y) ^ 2 - 2 * c1 * Z y - c2 * W y + c3 := (hrhs y hy).2.2.2
        have hZdef : dx6A70 (dx6A70 W) y = 3 * (W y) ^ 2 - 2 * c1 * W y + c2 - 2 * Z y := by
          have : Z y = (3 * (W y) ^ 2 - 2 * c1 * W y + c2 - dx6A70 (dx6A70 W) y) / 2 := rfl
          linarith
        rw [hd', h4, hZdef]; ring
      intro y hy
      refine ⟨(hrhs y hy).1, (hrhs y hy).2.1, ?_, ?_, ?_⟩
      · change HasDerivAt (fun x => fromJet (y.1, x))
          (field H (W y, Z y, dx6A70 Z y - W y * dx6A70 W y, dx6A70 W y)) y.2
        rw [hfieldH]
        apply hasDerivAt_prod4
        · exact hasDerivAt_dx6A70 hD hW_cd hy
        · convert hasDerivAt_dx6A70 hD hZ_cd hy using 1; ring
        · rw [← hdxP_eq y hy]; exact hasDerivAt_dx6A70 hD hP_cd hy
        · have hZdef : dx6A70 (dx6A70 W) y = -(-3 * (W y) ^ 2 + 2 * Z y + 2 * c1 * W y - c2) := by
            have : Z y = (3 * (W y) ^ 2 - 2 * c1 * W y + c2 - dx6A70 (dx6A70 W) y) / 2 := rfl
            linarith
          rw [← hZdef]; exact hasDerivAt_dx6A70 hD hdxW_cd hy
      · change HasDerivAt (fun t => fromJet (t, y.2))
          (field K (W y, Z y, dx6A70 Z y - W y * dx6A70 W y, dx6A70 W y) -
            (c1 / 2) • field H (W y, Z y, dx6A70 Z y - W y * dx6A70 W y, dx6A70 W y)) y.1
        rw [hfieldK, hfieldH]
        simp only [Prod.mk_sub_mk, Prod.smul_mk, smul_eq_mul]
        apply hasDerivAt_prod4
        · have h1 := hasDerivAt_dt6A70 hD hW_cd hy
          convert h1 using 1
          rw [hdtW_eq y hy]; ring
        · have h2 := hasDerivAt_dt6A70 hD hZ_cd hy
          convert h2 using 1
          rw [hdtZ_eq y hy]; ring
        · have h3 := hasDerivAt_dt6A70 hD hP_cd hy
          have hdtP : dt6A70 (fun s => dx6A70 Z s - W s * dx6A70 W s) y =
              dt6A70 (dx6A70 Z) y - (dt6A70 W y * dx6A70 W y + W y * dt6A70 (dx6A70 W) y) := by
            have hd := (hasDerivAt_dt6A70 hD hdxZ_cd hy).sub
              ((hasDerivAt_dt6A70 hD hW_cd hy).mul (hasDerivAt_dt6A70 hD hdxW_cd hy))
            exact hd.deriv
          have hschwarz : dt6A70 (dx6A70 Z) y = dx6A70 (dt6A70 Z) y :=
            dt6A70_dx6A70_eq_dx6A70_dt6A70 hD hZ_cd hy
          rw [dx6A70_congr hD hdtZ_eq hy] at hschwarz
          have hdw := hasDerivAt_dx6A70 hD hW_cd hy
          have hdz := hasDerivAt_dx6A70 hD hZ_cd hy
          have hdp := hasDerivAt_dx6A70 hD hP_cd hy
          have hdxw := hasDerivAt_dx6A70 hD hdxW_cd hy
          have hdxz := hasDerivAt_dx6A70 hD hdxZ_cd hy
          have hd_dtZ : HasDerivAt (fun x =>
              W (y.1, x) * (dx6A70 Z (y.1, x) - W (y.1, x) * dx6A70 W (y.1, x)) +
              ((W (y.1, x)) ^ 2 - Z (y.1, x)) * dx6A70 W (y.1, x) -
              (c1 / 2) * dx6A70 Z (y.1, x))
              (dx6A70 W y * (dx6A70 Z y - W y * dx6A70 W y) +
                W y * dx6A70 (fun s => dx6A70 Z s - W s * dx6A70 W s) y +
                ((2 * W y * dx6A70 W y - dx6A70 Z y) * dx6A70 W y +
                  ((W y) ^ 2 - Z y) * dx6A70 (dx6A70 W) y) -
                (c1 / 2) * dx6A70 (dx6A70 Z) y) y.2 := by
            have h' := ((hdw.mul hdp).add (((hdw.pow 2).sub hdz).mul hdxw)).sub
              (hdxz.const_mul (c1 / 2))
            exact (h'.congr_deriv (by (try simp only [Nat.cast_ofNat, Nat.reduceSub, pow_one, Pi.sub_apply, Pi.pow_apply]); try ring)).congr_of_eventuallyEq (Filter.Eventually.of_forall fun x => by dsimp only [Pi.add_apply, Pi.sub_apply, Pi.mul_apply, Pi.div_apply, Pi.pow_apply]; try ring)
          have h4 : dx6A70 (dx6A70 Z) y =
              (dx6A70 W y) ^ 2 / 2 - (W y) ^ 3 + 4 * W y * Z y +
                c1 * (W y) ^ 2 - 2 * c1 * Z y - c2 * W y + c3 := (hrhs y hy).2.2.2
          have hZdef : dx6A70 (dx6A70 W) y = 3 * (W y) ^ 2 - 2 * c1 * W y + c2 - 2 * Z y := by
            have : Z y = (3 * (W y) ^ 2 - 2 * c1 * W y + c2 - dx6A70 (dx6A70 W) y) / 2 := rfl
            linarith
          convert h3 using 1
          rw [hdtP, hschwarz, show dx6A70 (fun s =>
              W s * (dx6A70 Z s - W s * dx6A70 W s) +
              ((W s) ^ 2 - Z s) * dx6A70 W s - (c1 / 2) * dx6A70 Z s) y = _ from hd_dtZ.deriv,
              hdxP_eq y hy, hdtW_eq y hy, hdtdxW_eq y hy, h4, hZdef]
          ring
        · have h4 := hasDerivAt_dt6A70 hD hdxW_cd hy
          convert h4 using 1
          rw [hdtdxW_eq y hy]; ring
      · show u y = 2 * ((u y + c1) / 2) - c1; ring
