import OMAStatements.S_oeis_a308649
import Mathlib

open OMA.S_oeis_a308649

theorem an (c b n : ℕ) : ((c : ℤ) * (n : ℤ) + (b : ℤ)).natAbs = c * n + b := by
  have : ((c : ℤ) * (n : ℤ) + (b : ℤ)) = ((c * n + b : ℕ) : ℤ) := by push_cast; ring
  rw [this, Int.natAbs_natCast]

theorem ac2 (a b : ℕ) (hab : a < b) (ha : a.Prime)
    (hgap : ∀ t, a < t → t < b → ¬ t.Prime) :
    Nat.count Nat.Prime b = Nat.count Nat.Prime a + 1 := by
  obtain ⟨d, rfl⟩ : ∃ d, b = a + 1 + d := ⟨b - a - 1, by omega⟩
  induction d with
  | zero => simp [Nat.count_succ, ha]
  | succ d ih =>
    rw [show a + 1 + (d + 1) = (a + 1 + d) + 1 by ring, Nat.count_succ,
      ih (by omega) (fun t h1 h2 => hgap t h1 (by omega))]
    simp [hgap (a + 1 + d) (by omega) (by omega)]

theorem anp (t q : ℕ) (hq : 1 < q := by norm_num) (hd : q ∣ t := by omega)
    (hlt : q < t := by omega) : ¬ t.Prime := by
  intro ht
  rcases ht.eq_one_or_self_of_dvd q hd with h | h <;> omega

theorem aa : ∀ p : ℕ, p.Prime → ∃ n : ℤ,
    ¬ (p : ℤ) ∣ ∏ i, ((![210, 210, 210, 210, 210, 210] : Fin 6 → ℤ) i * n +
      (![59, 61, 67, 71, 73, 79] : Fin 6 → ℤ) i) := by
  intro p hp
  simp only [Fin.prod_univ_six]
  simp
  by_cases h : (p : ℤ) ∣ 59 * 61 * 67 * 71 * 73 * 79
  · refine ⟨1, ?_⟩
    have h' : p ∣ 59 * 61 * 67 * 71 * 73 * 79 := by exact_mod_cast h
    have hle : p ≤ 79 := by
      have e : ∀ q : ℕ, q.Prime → p ∣ q → p = q := fun q hq hd => (Nat.prime_dvd_prime_iff_eq hp hq).1 hd
      rcases hp.dvd_mul.1 h' with h' | h6
      · rcases hp.dvd_mul.1 h' with h' | h5
        · rcases hp.dvd_mul.1 h' with h' | h4
          · rcases hp.dvd_mul.1 h' with h' | h3
            · rcases hp.dvd_mul.1 h' with h1 | h2
              · have := e 59 (by norm_num) h1; omega
              · have := e 61 (by norm_num) h2; omega
            · have := e 67 (by norm_num) h3; omega
          · have := e 71 (by norm_num) h4; omega
        · have := e 73 (by norm_num) h5; omega
      · have := e 79 (by norm_num) h6; omega
    have hp2 := hp.two_le
    have hnd : ¬ (p : ℤ) ∣ 269 * 271 * 277 * 281 * 283 * 289 := by
      have : ¬ p ∣ 269 * 271 * 277 * 281 * 283 * 289 := by
        interval_cases p <;> revert hp h' <;> norm_num
      exact_mod_cast this
    norm_num at hnd ⊢
    exact hnd
  · exact ⟨0, by simpa using h⟩

theorem OMA.solution : type_of% @OMA.S_oeis_a308649.main := by
  intro hD
  have hS := hD 6 ![210, 210, 210, 210, 210, 210] ![59, 61, 67, 71, 73, 79] (by decide) aa
  refine Set.Infinite.mono ?_
    (hS.image (f := fun n => 210 * n + 59) (by intro a _ b _ h; simp at h; omega))
  rintro _ ⟨n, hn, rfl⟩
  have h0 := (hn 0).2
  have h1 := (hn 1).2
  have h2 := (hn 2).2
  have h3 := (hn 3).2
  have h4 := (hn 4).2
  have h5 := (hn 5).2
  simp only [Matrix.cons_val] at h0 h1 h2 h3 h4 h5
  have a0 := an 210 59 n
  have a1 := an 210 61 n
  have a2 := an 210 67 n
  have a3 := an 210 71 n
  have a4 := an 210 73 n
  have a5 := an 210 79 n
  norm_num only [Nat.cast_ofNat] at a0 a1 a2 a3 a4 a5
  rw [a0] at h0
  rw [a1] at h1
  rw [a2] at h2
  rw [a3] at h3
  rw [a4] at h4
  rw [a5] at h5
  have c1 : Nat.count Nat.Prime (210 * n + 61) = Nat.count Nat.Prime (210 * n + 59) + 1 := by
    apply ac2 _ _ (by omega) h0
    intro t ht1 ht2
    exact anp t 2
  have c2 : Nat.count Nat.Prime (210 * n + 67) = Nat.count Nat.Prime (210 * n + 61) + 1 := by
    apply ac2 _ _ (by omega) h1
    intro t ht1 ht2
    obtain h | h | h | h | h : t = 210 * n + 62 ∨ t = 210 * n + 63 ∨ t = 210 * n + 64 ∨
        t = 210 * n + 65 ∨ t = 210 * n + 66 := by omega
    · exact anp t 2
    · exact anp t 3
    · exact anp t 2
    · exact anp t 5
    · exact anp t 2
  have c3 : Nat.count Nat.Prime (210 * n + 71) = Nat.count Nat.Prime (210 * n + 67) + 1 := by
    apply ac2 _ _ (by omega) h2
    intro t ht1 ht2
    obtain h | h | h : t = 210 * n + 68 ∨ t = 210 * n + 69 ∨ t = 210 * n + 70 := by omega
    · exact anp t 2
    · exact anp t 3
    · exact anp t 2
  have c4 : Nat.count Nat.Prime (210 * n + 73) = Nat.count Nat.Prime (210 * n + 71) + 1 := by
    apply ac2 _ _ (by omega) h3
    intro t ht1 ht2
    exact anp t 2
  have c5 : Nat.count Nat.Prime (210 * n + 79) = Nat.count Nat.Prime (210 * n + 73) + 1 := by
    apply ac2 _ _ (by omega) h4
    intro t ht1 ht2
    obtain h | h | h | h | h : t = 210 * n + 74 ∨ t = 210 * n + 75 ∨ t = 210 * n + 76 ∨
        t = 210 * n + 77 ∨ t = 210 * n + 78 := by omega
    · exact anp t 2
    · exact anp t 3
    · exact anp t 2
    · exact anp t 7
    · exact anp t 2
  set k := Nat.count Nat.Prime (210 * n + 59) with hk
  have e0 : Nat.nth Nat.Prime k = 210 * n + 59 := Nat.nth_count h0
  have e1 : Nat.nth Nat.Prime (k + 1) = 210 * n + 61 := by rw [← c1]; exact Nat.nth_count h1
  have e2 : Nat.nth Nat.Prime (k + 2) = 210 * n + 67 := by
    rw [show k + 2 = Nat.count Nat.Prime (210 * n + 67) by omega]; exact Nat.nth_count h2
  have e3 : Nat.nth Nat.Prime (k + 3) = 210 * n + 71 := by
    rw [show k + 3 = Nat.count Nat.Prime (210 * n + 71) by omega]; exact Nat.nth_count h3
  have e4 : Nat.nth Nat.Prime (k + 4) = 210 * n + 73 := by
    rw [show k + 4 = Nat.count Nat.Prime (210 * n + 73) by omega]; exact Nat.nth_count h4
  have e5 : Nat.nth Nat.Prime (k + 5) = 210 * n + 79 := by
    rw [show k + 5 = Nat.count Nat.Prime (210 * n + 79) by omega]; exact Nat.nth_count h5
  refine ⟨k, e0.symm, ?_⟩
  simp only [det, P, e0, e1, e2, e3, e4, e5]
  push_cast
  ring_nf
  norm_num
