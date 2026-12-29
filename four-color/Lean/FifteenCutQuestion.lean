import FifteenCutGlyph

/-!
两个片段应当看成一样，当且仅当任意前后文的回返数相同。逐一接上九种两列试件，只问是否恰有一路，也能判定这种等价。
-/
namespace Xinghan.Marked.Cut

open Wheel

theorem pin_step {i j k : Nat} (hi : i≤2) (hj : j≤2) (hk : k≤2) (s : Strip) :
    back (s++pin j i) k=decide (k=i ∧ flow s k=some j) := by
  rw [back,flow_join]
  cases e : flow s k with
  | none => simp
  | some v =>
    have a := within hk e
    simp only [Option.bind_some,unit hj hi a]
    by_cases u : v=j
    · subst v;simp [eq_comm]
    simp [u]

theorem probe {i j : Nat} (hi : i≤2) (hj : j≤2) (s : Strip) :
    fixed (s++pin j i)=(decide (flow s i=some j)).toNat := by
  rw [fixed,pin_step hi hj (by decide),pin_step hi hj (by decide),pin_step hi hj (by decide)]
  rcases (show i=0 ∨ i=1 ∨ i=2 by omega) with rfl|rfl|rfl <;> simp

theorem query {i j : Nat} (hi : i≤2) (hj : j≤2) (s : Strip) :
    solo (s++pin j i)=1 ↔ flow s i=some j := by
  simp [solo,probe hi hj]

def matched (u v : Strip) := ∀ t : Strip, t.length=2 → solo (u++t)=solo (v++t)

theorem recovers {u v : Strip} (h : matched u v) {i j : Nat} (hi : i≤2)
    (a : flow u i=some j) : flow v i=some j := by
  have b := within hi a
  rw [←query hi b,h (pin j i) (pin_size ..) |>.symm,query hi b]
  exact a

theorem all_entries {u v : Strip} (h : matched u v) : same u v := by
  intro i hi
  cases a : flow u i with
  | some j => exact (recovers h hi a).symm
  | none =>
    cases b : flow v i with
    | none => rfl
    | some j => exact a.symm.trans (recovers (u:=v) (v:=u) (fun t l => (h _ l).symm) hi b)

theorem key_complete (u v : Strip) : matched u v ↔ key u=key v := by
  constructor
  · intro h;exact same_key (all_entries h)
  intro h t _
  have a := gives_same (congruent (faithful h) [] t)
  simpa [solo] using congrArg (fun j => (decide (j=1)).toNat) a

theorem all_contexts (u v : Strip) : matched u v ↔
    ∀ l r : Strip, fixed (l++u++r)=fixed (l++v++r) := by
  constructor
  · intro h l r;exact gives_same (congruent (all_entries h) l r)
  intro h t _
  simpa [solo] using congrArg (fun j => (decide (j=1)).toNat) (h [] t)

theorem four_bits (b : Nat) (f : Strip → Nat) (k : ∀ u, f u<2^b)
    (h : ∀ u v, f u=f v → matched u v) : 4≤b := by
  have e : 16≤2^b := by
    apply bits_bound (fun i => f (short i)) (fun _ _ => k _)
    intro i hi j hj s
    have u := (key_complete _ _).mp (h _ _ s)
    rw [(builds _ hi).1,(builds _ hj).1] at u
    exact u
  by_cases l : b≤3
  · have g : 2^b≤8 := Nat.pow_le_pow_right (by decide) l
    omega
  omega

end Xinghan.Marked.Cut
