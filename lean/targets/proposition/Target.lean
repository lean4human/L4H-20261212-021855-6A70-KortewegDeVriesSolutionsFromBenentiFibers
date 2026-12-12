import Mathlib

def wishpool_target_prop : Prop :=
  ∀ c : Polynomial ℝ, c.Monic → c.natDegree = 5 →
    (∃ roots : Fin 5 → ℝ, Function.Injective roots ∧ ∀ i, c.eval (roots i) = 0) →
    let c1 := c.coeff 4
    let c2 := c.coeff 3
    let c3 := c.coeff 2
    let c4 := c.coeff 1
    let c5 := c.coeff 0
    let phaseSpace := ℝ × ℝ × ℝ × ℝ
    -- The remainder of c modulo X^2 + w*X + z is g1*X + g2.
    let g1 := fun (w z : ℝ) =>
      w^4 - 3*w^2*z + z^2 + c1*(-w^3 + 2*w*z) + c2*(w^2 - z) - c3*w + c4
    let g2 := fun (w z : ℝ) =>
      w^3*z - 2*w*z^2 + c1*(-w^2*z + z^2) + c2*w*z - c3*z + c5
    let H : phaseSpace → ℝ := fun (w, z, p, q) => p*q + w*q^2/2 + g1 w z
    let K : phaseSpace → ℝ := fun (w, z, p, q) =>
      p^2/2 + w*p*q + (w^2-z)*q^2/2 + g2 w z
    let momentum : phaseSpace → ℝ × ℝ := fun s => (H s, -K s)
    let field : (phaseSpace → ℝ) → phaseSpace → phaseSpace := fun G (w, z, p, q) =>
      (deriv (fun r : ℝ => G (w, z, r, q)) p,
        deriv (fun r : ℝ => G (w, z, p, r)) q,
        -deriv (fun r : ℝ => G (r, z, p, q)) w,
        -deriv (fun r : ℝ => G (w, r, p, q)) z)
    let dx := fun (v : ℝ × ℝ → ℝ) (y : ℝ × ℝ) => deriv (fun x => v (y.1, x)) y.2
    let dt := fun (v : ℝ × ℝ → ℝ) (y : ℝ × ℝ) => deriv (fun t => v (t, y.2)) y.1
    ∀ (h f : ℝ) (regular realRegion : Bool),
      (regular = true ↔ ∀ s, momentum s = (h, f) →
        Function.Surjective (fderiv ℝ momentum s)) →
      let inRegion : phaseSpace → Prop := fun (w, z, _, _) =>
        (0 ≤ w^2 - 4*z) ↔ realRegion = true
      ∀ (D : Set (ℝ × ℝ)), IsOpen D → D.Nonempty →
        ∀ u : ℝ × ℝ → ℝ, ContDiffOn ℝ ⊤ u D →
          let W := fun y => (u y + c1)/2
          let Z := fun y => (3*(W y)^2 - 2*c1*W y + c2 - dx (dx W) y)/2
          let fromJet : ℝ × ℝ → phaseSpace := fun y =>
            (W y, Z y, dx Z y - W y*dx W y, dx W y)
          (∃ phase : ℝ × ℝ → phaseSpace, ContDiffOn ℝ ⊤ phase D ∧
            ∀ y ∈ D, momentum (phase y) = (h, f) ∧ inRegion (phase y) ∧
              HasDerivAt (fun x => phase (y.1, x)) (field H (phase y)) y.2 ∧
              HasDerivAt (fun t => phase (t, y.2))
                (field K (phase y) - (c1/2) • field H (phase y)) y.1 ∧
              u y = 2*(phase y).1 - c1) ↔
          (∀ y ∈ D, momentum (fromJet y) = (h, f) ∧ inRegion (fromJet y) ∧
            dt u y = -(dx (dx (dx u)) y)/2 + (3/2)*u y*dx u y ∧
            dx (dx Z) y = (dx W y)^2/2 - (W y)^3 + 4*W y*Z y +
              c1*(W y)^2 - 2*c1*Z y - c2*W y + c3)
