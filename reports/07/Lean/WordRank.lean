import Words
import QuotientGrowth

noncomputable section
namespace Fifth.Words

variable {r : ℕ} (O : List (Fin r) → Bool)

def copies (v : List (Fin r)) : ℕ → List (Fin r)
  | 0 => []
  | n+1 => copies v n ++ v

def NoCycle : Prop := ∀ v k, 0 < k → Same O (copies v k) [] → Same O v []

theorem count_criterion (hs : Swaps O) (hu : Undo O) :
    letI := observableGroup O hs hu
    let A := fun i => state O [i]
    (NoCycle O ∧ ¬ GrowthBound A 1 ∧ GrowthBound A 2) ↔
      Nonempty (State O ≃+ ℤ × ℤ) := by
  let _ := observableGroup O hs hu
  have hx (w : List (Fin r)) (n : ℕ) : state O (copies w n) = n • state O w := by
    induction n with
    | zero => rw [zero_smul]; rfl
    | succ n ih => rw [copies,state_append,ih,succ_nsmul]
  have hc : NoCycle O ↔ Module.IsTorsionFree ℤ (State O) := by
    constructor
    · intro hp
      apply Module.IsTorsionFree.of_smul_eq_zero
      intro n x h
      by_cases hn : n = 0
      · exact Or.inl hn
      right
      obtain ⟨w,rfl⟩ := state_surjective O x
      change state O w = state O []
      apply (state_eq O w []).mpr
      apply hp w n.natAbs (by omega)
      apply (state_eq O _ _).mp
      rw [hx]
      change _ = (0 : State O)
      have e : (n.natAbs : ℤ) • state O w = 0 := by
        rcases le_or_gt 0 n with a|a
        · rw [Int.natCast_natAbs,abs_of_nonneg a]; exact h
        · rw [Int.natCast_natAbs,abs_of_neg a,neg_smul,h,neg_zero]
      simpa using e
    · intro h w n hn e
      let _ := h
      have a : state O (copies w n) = 0 := (state_eq O _ _).mpr e
      rw [hx] at a
      have b : (n:ℤ) • state O w = 0 := by simpa using a
      exact (state_eq O _ _).mp ((smul_eq_zero.mp b).resolve_left (by omega))
  constructor
  · rintro ⟨hn,h⟩
    let _ := hc.mp hn
    exact (growth_rank_two (letters_span O hs hu)).mp h
  · rintro ⟨e⟩
    have ti : Module.IsTorsionFree ℤ (State O) := by
      apply Module.IsTorsionFree.of_smul_eq_zero
      intro n x h
      by_cases hz : n = 0
      · exact Or.inl hz
      · have he : n • e x = 0 := by rw [← map_zsmul,h,map_zero]
        exact Or.inr (e.injective ((smul_eq_zero.mp he).resolve_left hz |>.trans e.map_zero.symm))
    let _ := ti
    exact ⟨hc.mpr ti,(growth_rank_two (letters_span O hs hu)).mpr ⟨e⟩⟩

end Fifth.Words
