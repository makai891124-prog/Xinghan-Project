import FifteenContactPrefix

/-!
四个相互排斥的对照需要占满所有前缀位置。若第一问适合 2*，总能给 1* 选出另一组四个对照使这一问全无帮助。
-/
namespace Xinghan.Marked.Contact.Fault

def high (q : Kind) := weight (.two none) u v w .three q
def low (r : Option P) (q : Kind) := weight (.one none) a b c (.two r) q

theorem high_one (q : Kind) : high q ≤ 1 := by
  cases q with
  | one t =>
    cases t with
    | none => decide
    | some i => cases i <;> decide
  | two _ => exact Nat.zero_le _
  | _ => decide

theorem low_one (r : Option P) (q : Kind) : low r q ≤ 1 := by
  by_cases e : ∃ i, q = Kind.two (some i)
  · obtain ⟨i,rfl⟩ := e
    cases i <;> exact Nat.le_refl 1
  have eq (i : P) := only_two i q (fun h => e ⟨i,h⟩)
  simp only [low,weight,a,b,c,fee,← eq,ite_true,Nat.zero_add]
  split <;> omega

theorem opposite (q : Kind) (m : 0 < high q) : ∃ r, low r q = 0 := by
  cases q with
  | zero => exact ⟨none,rfl⟩
  | one t =>
    cases t with
    | none => contradiction
    | some i =>
      refine ⟨some i,?_⟩
      cases i <;> rfl
  | _ => contradiction

theorem necessary {e t} (h : robust e t) : 5*(e+1) ≤ t := by
  apply Nat.le_of_not_gt
  intro bad
  cases h with
  | done stop =>
    have m : Kind.silent = Kind.three := stop _ _ trivial trivial (Nat.zero_le e) (Nat.zero_le e)
    contradiction
  | split q next =>
    have f : 0 < high q := first_needed next (by omega) (by decide) (by decide)
      (by decide) (by decide) high_one
    obtain ⟨r,z⟩ := opposite q f
    have g : 0 < low r q := first_needed next (by omega) (by decide) (by decide)
      (by decide) (by intro m; cases m) (low_one r)
    omega

theorem adaptive_exact (e t : Nat) : robust e t ↔ 5*(e+1) ≤ t := by
  refine ⟨necessary,fun h => ?_⟩
  exact restrict (recover e) h (fun _ hp _ => ⟨hp,Nat.le_refl _⟩)

end Xinghan.Marked.Contact.Fault
