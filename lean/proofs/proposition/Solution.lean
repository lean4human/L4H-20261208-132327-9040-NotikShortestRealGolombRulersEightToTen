-- trureturing-ref: 0b2406d0737e84908b560f6e12e77ba6505184bd
import Target
import D5.S3.Combinatorics.Golomb.NotikMinimizers

open D5.S3.Combinatorics.Golomb
open D5.S3.Combinatorics.Golomb.Replay

private theorem notik_real_ruler_iff {k : ℕ} {x : Fin (k + 1) → ℝ} :
    notikRealRuler x ↔ x 0 = 0 ∧ RealGolomb x := by
  constructor
  · rintro ⟨h0, hmin, hsep⟩
    exact ⟨h0, ⟨hmin, hsep⟩⟩
  · rintro ⟨h0, ⟨hmin, hsep⟩⟩
    exact ⟨h0, hmin, hsep⟩

private theorem notik_cast_ruler_iff {k : ℕ} {z : Fin (k + 1) → ℤ} :
    notikRealRuler (notikCastMarks z) ↔ notikIntegerRuler z := by
  unfold notikRealRuler notikIntegerRuler notikCastMarks
  constructor
  · rintro ⟨h0, hmin, hsep⟩
    refine ⟨?_, ?_, ?_⟩
    · exact_mod_cast h0
    · intro i j hij
      have h : (1 : ℤ) ≤ z j - z i := by exact_mod_cast hmin i j hij
      omega
    · intro i j a b hij hab hne
      have h : (1 : ℤ) ≤ |(z j - z i) - (z b - z a)| := by
        exact_mod_cast hsep i j a b hij hab hne
      exact sub_ne_zero.mp (abs_pos.mp (lt_of_lt_of_le Int.zero_lt_one h))
  · rintro ⟨h0, hmono, hsep⟩
    refine ⟨?_, ?_, ?_⟩
    · exact_mod_cast h0
    · intro i j hij
      have hlt := hmono hij
      have h : (1 : ℤ) ≤ z j - z i := by omega
      exact_mod_cast h
    · intro i j a b hij hab hne
      have hpos := abs_pos.mpr (sub_ne_zero.mpr (hsep i j a b hij hab hne))
      have h : (1 : ℤ) ≤ |(z j - z i) - (z b - z a)| := by omega
      exact_mod_cast h

private theorem notik_minimum_sets {k : ℕ} {t : ℤ} (h : NotikMinimizers.MinimumAt k t) :
    notikRealMinimizers k = notikCastMarks '' notikIntegerMinimizers k := by
  obtain ⟨⟨w, hw0, hwt, hwG⟩, hbound, hintegral⟩ := h
  have hw : notikRealRuler (notikCastMarks w) := by
    apply notik_real_ruler_iff.mpr
    refine ⟨?_, hwG⟩
    simp [notikCastMarks, hw0]
  have lower {x : Fin (k + 1) → ℝ} (hx : notikRealRuler x) :
      (t : ℝ) ≤ x (Fin.last k) := by
    obtain ⟨hx0, hxG⟩ := notik_real_ruler_iff.mp hx
    simpa [endLength, hx0] using hbound x hxG
  have lowerInt {z : Fin (k + 1) → ℤ} (hz : notikIntegerRuler z) :
      t ≤ z (Fin.last k) := by
    have hle := lower (notik_cast_ruler_iff.mpr hz)
    exact_mod_cast (show (t : ℝ) ≤ (z (Fin.last k) : ℝ) from hle)
  ext x
  constructor
  · rintro ⟨hx, hbest⟩
    have hle : x (Fin.last k) ≤ (t : ℝ) := by
      simpa [notikCastMarks, hwt] using hbest _ hw
    have hlast := le_antisymm hle (lower hx)
    obtain ⟨hx0, hxG⟩ := notik_real_ruler_iff.mp hx
    have hlen : endLength x = (t : ℝ) := by
      simpa [endLength, hx0] using hlast
    choose z hz using hintegral x hxG hx0 hlen
    have hcast : notikCastMarks z = x := funext fun i => (hz i).symm
    have hzG : notikIntegerRuler z := by
      apply notik_cast_ruler_iff.mp
      rwa [hcast]
    have hzt : z (Fin.last k) = t := by
      exact_mod_cast (hz (Fin.last k)).symm.trans hlast
    exact ⟨z, ⟨hzG, fun u hu => hzt ▸ lowerInt hu⟩, hcast⟩
  · rintro ⟨z, ⟨hz, hbest⟩, rfl⟩
    refine ⟨notik_cast_ruler_iff.mpr hz, ?_⟩
    intro y hy
    have hle : z (Fin.last k) ≤ t := hwt ▸ hbest w (notik_cast_ruler_iff.mp hw)
    exact (Int.cast_le.mpr hle).trans (lower hy)

theorem wishpool_solution : wishpool_target_prop := by
  obtain ⟨h8, h9, h10⟩ := NotikMinimizers.result
  exact ⟨notik_minimum_sets h8, notik_minimum_sets h9, notik_minimum_sets h10⟩
