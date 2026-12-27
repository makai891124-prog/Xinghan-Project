import ThirteenAdLift

/-! 正负方向分别计数。一处切口的一次回退只能抵消同一切口的一次前进。 -/

namespace Xinghan.Joint

open Classical

variable {V : Type} {R : V → V → Prop} {W : V → V → Int}
  {F M : V → Int} {a b : V} {es : List (V × V)}

def floorTen (F M : V → Int) (k : Int) (a : V) := (liftTen F M a - k - 1) / 10

def cutTen (W : V → V → Int) (F M : V → Int) (k : Int) (a b : V) : Int :=
  edgeTurn W F M a b + floorTen F M k b - floorTen F M k a

theorem Travel.cut_total (t : Travel R a b es) (W : V → V → Int) (F M : V → Int) (k : Int) :
    lineSum (cutTen W F M k) es =
      lineSum (edgeTurn W F M) es + floorTen F M k b - floorTen F M k a := by
  induction t with
  | here => simp [lineSum]
  | next e _ ih =>
    rw [line_cons,line_cons,ih,cutTen]
    omega

theorem LiftFive.cut_law (h : LiftFive R W F M) (t : Travel R a a es) (k : Int) :
    2 * lineSum (cutTen W F M k) es = lineSum W es := by
  rw [t.cut_total W F M k]
  have := h.sum t
  omega

theorem LiftFive.across (h : LiftFive R W F M) (e : R a b) (k : Int) :
    -1 ≤ cutTen W F M k a b ∧ cutTen W F M k a b ≤ 1 ∧
    (cutTen W F M k a b = 1 ↔
      (liftTen F M a - k) % 10 = 0 ∧ (liftTen F M b - k - 1) % 10 = 0) ∧
    (cutTen W F M k a b = -1 ↔
      (liftTen F M b - k) % 10 = 0 ∧ (liftTen F M a - k - 1) % 10 = 0) := by
  have v := h.step e
  unfold OneTick at v
  simp only [cutTen,floorTen]
  omega

theorem Travel.positive_edge (t : Travel R a b es) (p : 0 < lineSum W es) :
    ∃ u v, (u,v) ∈ es ∧ R u v ∧ 0 < W u v := by
  induction t with
  | here => simp [lineSum] at p
  | @next u v _ _ e _ ih =>
    rw [line_cons] at p
    by_cases pos : 0 < W u v
    · exact ⟨_,_,List.mem_cons_self,e,pos⟩
    obtain ⟨a,b,m,s,h⟩ := ih (by omega)
    exact ⟨_,_,List.mem_cons_of_mem _ m,s,h⟩

theorem LiftFive.hit (h : LiftFive R W F M) (t : Travel R a a es)
    (p : 0 < lineSum W es) (k : Int) :
    ∃ u v, (u,v) ∈ es ∧ R u v ∧
      (liftTen F M u - k) % 10 = 0 ∧ (liftTen F M v - k - 1) % 10 = 0 ∧
      5 * W u v + F v - F u = 1 := by
  have s := h.cut_law t k
  obtain ⟨u,v,m,e,y⟩ := t.positive_edge (W := cutTen W F M k) (by omega)
  obtain ⟨_,b,f,_⟩ := h.across e k
  obtain ⟨l,r⟩ := f.mp (by omega)
  refine ⟨u,v,m,e,l,r,?_⟩
  have := (h.identities e).2
  have step := h.step e
  unfold OneTick at step
  omega

end Xinghan.Joint
