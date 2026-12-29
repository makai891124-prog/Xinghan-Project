import SeamCurrent

noncomputable section
open scoped BigOperators
namespace Xinghan.Boundary

/-! Group orientations by the marked zero slot at each vertex (height 1).
Any two different completions of one layout give a fixed-point-free
involution of its entire fibre. All ambiguous fibres therefore contribute
zero in characteristic two. No enumeration of layouts is required. -/

open Classical
variable {n m : ℕ} {s : Side n m}

abbrev State (s : Side n m) := Fin s.vertices → Phase
abbrev Layout (s : Side n m) := Fin s.vertices → D

def layout (s : Side n m) (u : State s) : Layout s := fun v => (u v).1

def reflect (x : Phase) : Phase := (x.1,!x.2)

lemma heights_reflect (x : Phase) (i : D) :
    heights (reflect x) i = (heights x i).rev := by
  rcases x with ⟨a,b⟩
  fin_cases a <;> cases b <;> fin_cases i <;> rfl

lemma phase_options {x y : Phase} (h : x.1 = y.1) : x = y ∨ x = reflect y := by
  by_cases e : x.2 = y.2
  · exact Or.inl (Prod.ext h e)
  exact Or.inr (Prod.ext h (show x.2 = !y.2 by revert e; cases x.2 <;> cases y.2 <;> simp))

lemma same_flat {x y : Phase} (h : x.1 = y.1) (i : D) :
    (heights x i).val = 1 ↔ (heights y i).val = 1 := by
  rcases phase_options h with he|he
  · rw [he]
  rw [he,heights_reflect,Fin.val_rev]
  omega

def exchange (s : Side n m) (u v w : State s) : State s :=
  fun i => if (u i).2 = (v i).2 then w i else reflect (w i)

lemma layout_exchange (u v w : State s) : layout s (exchange s u v w) = layout s w := by
  funext i
  simp only [layout,exchange]
  split <;> rfl

lemma exchange_twice (u v w : State s) : exchange s u v (exchange s u v w) = w := by
  funext i
  simp only [exchange]
  split <;> simp [reflect]

lemma exchange_ne {u v : State s} (h : layout s u = layout s v) (hne : u ≠ v)
    (w : State s) : exchange s u v w ≠ w := by
  intro e
  apply hne
  funext i
  refine Prod.ext (congrFun h i) ?_
  have hi := congrFun e i
  by_contra hi'
  simp only [exchange,hi',↓reduceIte] at hi
  have he : (!(w i).2) = (w i).2 := congrArg Prod.snd hi
  exact (Bool.not_eq_self _).mp he

lemma slot_flat {u v : State s} (h : layout s u = layout s v) (i) :
    (s.readHeight u i).val = 1 ↔ (s.readHeight v i).val = 1 :=
  same_flat (congrFun h (s.incidence.symm i).1) _

lemma slot_exchange {u v w : State s} (h : layout s u = layout s v)
    (hw : layout s u = layout s w) (i) :
    (s.readHeight (exchange s u v w) i).val =
      if s.readHeight u i = s.readHeight v i then (s.readHeight w i).val
      else 2 - (s.readHeight w i).val := by
  let j := (s.incidence.symm i).1
  let k := (s.incidence.symm i).2
  change (heights (if (u j).2 = (v j).2 then w j else reflect (w j)) k).val =
    if heights (u j) k = heights (v j) k then (heights (w j) k).val
    else 2 - (heights (w j) k).val
  by_cases he : (u j).2 = (v j).2
  · rw [ite_eq_left he,show u j = v j from Prod.ext (congrFun h j) he,ite_eq_left rfl]
  have hr := (phase_options (show (u j).1 = (v j).1 from congrFun h j)).resolve_left
    (fun ht => he (congrArg Prod.snd ht))
  rw [ite_eq_right he,heights_reflect,Fin.val_rev]
  split
  next ha =>
    have hz : (heights (u j) k).val = 1 := by
      rw [hr,heights_reflect] at ha
      rw [hr,heights_reflect,ha]
      have hh := congrArg Fin.val ha
      rw [Fin.val_rev] at hh
      omega
    have := (same_flat (show (u j).1 = (w j).1 from congrFun hw j) k).mp hz
    omega
  next => omega

namespace Palette

def fits (a x y : D) := x.val + y.val + a.val = 2 ∨ x.val + y.val + a.val = 5

lemma both_ends {a x y u v : D} (h : fits a x y) (h' : fits a u v)
    (h1 : x.val = 1 ↔ u.val = 1) (h2 : y.val = 1 ↔ v.val = 1) :
    (x = u ∧ y = v) ∨ (a = 0 ∧ x ≠ u ∧ y ≠ v) := by
  simp only [fits] at h h'
  have ha : a.val < 3 := a.isLt
  have hx : x.val < 3 := x.isLt
  have hy : y.val < 3 := y.isLt
  have hu : u.val < 3 := u.isLt
  have hv : v.val < 3 := v.isLt
  have hxy : x.val = u.val ∧ y.val = v.val ∨
      a.val = 0 ∧ x.val ≠ u.val ∧ y.val ≠ v.val := by omega
  rcases hxy with ⟨he,hf⟩|⟨he,hf,hg⟩
  · exact Or.inl ⟨Fin.ext he,Fin.ext hf⟩
  exact Or.inr ⟨Fin.ext he,fun e => hf (congrArg Fin.val e),fun e => hg (congrArg Fin.val e)⟩

lemma exchange_ok {a : Word m} {d : Word n} {u v w : State s}
    (hu : Compatible s a d u) (hv : Compatible s a d v) (hw : Compatible s a d w)
    (h : layout s u = layout s v) (he : layout s u = layout s w) :
    Compatible s a d (exchange s u v w) := by
  constructor
  · intro i
    have eq : s.rim u i = s.rim v i :=
      Fin.ext (Nat.add_right_cancel ((hu.1 i).trans (hv.1 i).symm))
    unfold Side.rim at *
    rw [slot_exchange h he,ite_eq_left eq]
    exact hw.1 i
  · intro e
    have h0 := both_ends (a := a e) (x := s.ends u true e) (y := s.ends u false e)
      (u := s.ends v true e) (v := s.ends v false e) (hu.2 e) (hv.2 e)
      (slot_flat h _) (slot_flat h _)
    have h3 := hw.2 e
    unfold Side.ends at *
    rw [slot_exchange h he,slot_exchange h he]
    rcases h0 with ⟨hf,ht⟩|⟨ha,hf,ht⟩
    · rw [ite_eq_left hf,ite_eq_left ht]
      exact h3
    · rw [ite_eq_right hf,ite_eq_right ht,ha,Fin.val_zero]
      rw [ha,Fin.val_zero] at h3
      have := (s.readHeight w (.inr (e,true))).isLt
      have := (s.readHeight w (.inr (e,false))).isLt
      omega

end Palette
end Xinghan.Boundary
