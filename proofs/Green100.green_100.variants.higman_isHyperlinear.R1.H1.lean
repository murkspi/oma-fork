import OMAReductions.R_Green100_green_100_variants_higman_isHyperlinear_R1
import Mathlib

-- The sum of squared entries is the real part of trace of A* A, unchanged by unitary factors on either side; the triangle inequality is the Euclidean one for the entry vector.

namespace OMA.PG

noncomputable abbrev ssq {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) : ℝ :=
  ∑ i, ∑ j, ‖A i j‖ ^ 2

theorem sqe2 {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) :
    (ssq A : ℝ) = (Matrix.trace (A.conjTranspose * A)).re := by
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.conjTranspose_apply,
    Complex.re_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
  rw [Complex.mul_re, Complex.star_def, Complex.conj_re, Complex.conj_im, Complex.sq_norm,
    Complex.normSq_apply]
  ring

theorem li2 {n : ℕ} (W A : Matrix (Fin n) (Fin n) ℂ) (hW : star W * W = 1) :
    (ssq (W * A) : ℝ) = ssq A := by
  have hW' : W.conjTranspose * W = 1 := hW
  rw [sqe2, sqe2, Matrix.conjTranspose_mul, Matrix.mul_assoc,
    ← Matrix.mul_assoc W.conjTranspose, hW', Matrix.one_mul]

theorem ri2 {n : ℕ} (W A : Matrix (Fin n) (Fin n) ℂ) (hW : W * star W = 1) :
    (ssq (A * W) : ℝ) = ssq A := by
  rw [sqe2, sqe2]
  have e : (A * W).conjTranspose * (A * W) =
      W.conjTranspose * (A.conjTranspose * A * W) := by
    rw [Matrix.conjTranspose_mul]
    simp only [Matrix.mul_assoc]
  have hW' : W * W.conjTranspose = 1 := hW
  rw [e, Matrix.trace_mul_comm, Matrix.mul_assoc, hW', Matrix.mul_one]

noncomputable def vec {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) : EuclideanSpace ℂ (Fin n × Fin n) :=
  WithLp.toLp 2 (fun p => A p.1 p.2)

theorem nv2 {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) :
    ‖vec A‖ = Real.sqrt (ssq A) := by
  rw [EuclideanSpace.norm_eq, Fintype.sum_prod_type]
  rfl

theorem vad2 {n : ℕ} (A B : Matrix (Fin n) (Fin n) ℂ) : vec (A + B) = vec A + vec B := rfl

theorem h1 : OMA.R_Green100_green_100_variants_higman_isHyperlinear_R1.H1 := by
  intro n u v w
  have hw1 : star (w : Matrix (Fin n) (Fin n) ℂ) * w = 1 := Matrix.UnitaryGroup.star_mul_self w
  have hw2 : (w : Matrix (Fin n) (Fin n) ℂ) * star (w : Matrix (Fin n) (Fin n) ℂ) = 1 :=
    Matrix.mem_unitaryGroup_iff.mp w.prop
  refine ⟨?_, ?_, ?_⟩
  · unfold Green100.hsDist
    congr 2
    have e : ∀ i j, ((w * u : Matrix.unitaryGroup (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ) i j -
        ((w * v : Matrix.unitaryGroup (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ) i j =
        ((w : Matrix (Fin n) (Fin n) ℂ) * ((u : Matrix (Fin n) (Fin n) ℂ) - v)) i j := by
      intro i j
      rw [Matrix.mul_sub, Matrix.sub_apply]
      rfl
    simp_rw [e]
    exact li2 _ _ hw1
  · unfold Green100.hsDist
    congr 2
    have e : ∀ i j, ((u * w : Matrix.unitaryGroup (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ) i j -
        ((v * w : Matrix.unitaryGroup (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ) i j =
        (((u : Matrix (Fin n) (Fin n) ℂ) - v) * (w : Matrix (Fin n) (Fin n) ℂ)) i j := by
      intro i j
      rw [Matrix.sub_mul, Matrix.sub_apply]
      rfl
    simp_rw [e]
    exact ri2 _ _ hw2
  · unfold Green100.hsDist
    set U : Matrix (Fin n) (Fin n) ℂ := (↑u : Matrix (Fin n) (Fin n) ℂ)
    set V : Matrix (Fin n) (Fin n) ℂ := (↑v : Matrix (Fin n) (Fin n) ℂ)
    set Wm : Matrix (Fin n) (Fin n) ℂ := (↑w : Matrix (Fin n) (Fin n) ℂ)
    have s1 : ∀ A : Matrix (Fin n) (Fin n) ℂ, (ssq A : ℝ) / n =
        (ssq A : ℝ) / n := fun _ => rfl
    have key : ∀ A B : Matrix (Fin n) (Fin n) ℂ, (fun i j => A i j - B i j) = A - B := fun _ _ => rfl
    have t : Real.sqrt (ssq (U - Wm)) ≤
        Real.sqrt (ssq (U - V)) + Real.sqrt (ssq (V - Wm)) := by
      rw [← nv2, ← nv2, ← nv2]
      have : U - Wm = (U - V) + (V - Wm) := by abel
      rw [this, vad2]
      exact norm_add_le _ _
    have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    have nn : ∀ A : Matrix (Fin n) (Fin n) ℂ, (0 : ℝ) ≤ ssq A := fun A =>
      Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => by positivity
    change Real.sqrt (ssq (U - Wm) / n) ≤
      Real.sqrt (ssq (U - V) / n) + Real.sqrt (ssq (V - Wm) / n)
    rw [Real.sqrt_div (nn _), Real.sqrt_div (nn _), Real.sqrt_div (nn _), ← add_div]
    exact div_le_div_of_nonneg_right t (Real.sqrt_nonneg _)

end OMA.PG

theorem OMA.solution : OMA.R_Green100_green_100_variants_higman_isHyperlinear_R1.H1 := OMA.PG.h1
