import ThirdMask

noncomputable section
open FourColor FourColor.Hypermap Function
namespace Xinghan.Plane

open Classical
variable {V D : Type} {R : V → V → Prop} {G : Hypermap D} {k : D → V}


variable {S U K W : Finset V} {x y i a b t : V}
variable {P Q : V → Prop} {c d : V} {L M : Finset V}
variable {f : V → Hue} {u v w : Hue} {A : Reduction.Graph V}
open Fin.CommRing
variable {E H : Finset (V × V)}
variable {T : Tables V} {Z : V → Prop} {M : V → Prop}
def markRead (x i a b : V) (Z M : V → Prop) (f : V → Hue) : ℤ :=
  (if thirdRow x i b Z M f ∧ f a = white then 1 else 0) -
  (if thirdRow x i b Z M f ∧ f a = red then 1 else 0)

lemma read_mask (T : Tables V) (x i a b : V) (Z M : V → Prop) :
    maskedBias x i a b Z M T = ∑ f ∈ T, markRead x i a b Z M f := by
  unfold maskedBias bias thirdTable siteCount markRead
  simp only [Finset.filter_filter,Finset.sum_sub_distrib,Finset.sum_boole]

variable {j : V}

lemma mask_turn (t : joined H f) (w : viaEdges H y j) :
    Kempe.Link (byList H) f white red a y → Kempe.Link (byList H) f white red a j := by
  intro p
  have r : f y = f j := via_iff.mp t (connect_of_rel w)
  exact p.step w (by rw [Kempe.Two,←r]; exact p.ends)

lemma turn_joined (t : joined H f) :
    joined H (Kempe.switchAt (byList H) f white red a) := by
  intro g e
  have q : Kempe.Link (byList H) f white red a g.1 ↔
      Kempe.Link (byList H) f white red a g.2 :=
    ⟨mask_turn t (.inl e),mask_turn t (.inr e)⟩
  rw [Kempe.switchAt,Kempe.paint,Kempe.paint,t g e,propext q]

lemma walk_to_edges (t : colourRoute H a b red f) : connect (viaEdges H) a b := by
  induction t with
  | start => exact connect_refl _
  | step _ e _ h => exact connect_trans h (connect_of_rel e)

variable [Fintype V]

def fixedSize (H : Finset (V × V)) (x i a b : V) (Z M : V → Prop) :=
  siteCount (thirdTable x i b Z M (equalRows H)) a white

lemma single_mask (H : Finset (V × V)) (x i a b : V) (Z M : V → Prop) :
    maskedBias x i a b Z M (equalRows H) =
    if connect (viaEdges H) a b then (fixedSize H x i a b Z M : ℤ) else 0 := by
  let T := thirdTable x i b Z M (equalRows H)
  split
  next p =>
    have no : T.filter (fun f => f a = red) = ∅ := by
      apply Finset.eq_empty_of_forall_notMem
      intro f t
      obtain ⟨q,r⟩ := Finset.mem_filter.mp t
      obtain ⟨h,m⟩ := Finset.mem_filter.mp q
      have e := via_iff.mp (Finset.mem_filter.mp h).2 p
      exact (by decide : red ≠ white) (r.symm.trans (e.trans m.2.2.1))
    have q : siteCount T a red = 0 := by rw [siteCount,no,Finset.card_empty]
    change (siteCount T a white : ℤ) - siteCount T a red = (siteCount T a white : ℤ)
    rw [q,Nat.cast_zero,sub_zero]
  next p =>
    have same : siteCount T a white = siteCount T a red := by
      apply equal_by_switch (R:=byList H)
      intro f t
      obtain ⟨h,m⟩ := Finset.mem_filter.mp t
      exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
        ⟨Finset.mem_univ _,turn_joined (Finset.mem_filter.mp h).2⟩,
        bias_switch m (fun e => p (walk_to_edges e))⟩
    change (siteCount T a white : ℤ) - siteCount T a red = 0
    rw [same,sub_self]

def markedSum (E : Finset (V × V)) (x i a b : V) (Z M : V → Prop) : ℤ :=
  ∑ H ∈ E.powerset, (-1 : ℤ)^H.card *
    (if connect (viaEdges H) a b then (fixedSize H x i a b Z M : ℤ) else 0)

theorem marked_inclusion (E : Finset (V × V)) (x i a b : V) (Z M : V → Prop) :
    thirdSignal E x i a b Z M = markedSum E x i a b Z M := by
  rw [thirdSignal,read_mask,weighted_inclusion,markedSum]
  apply Finset.sum_congr rfl
  intro H _
  rw [←read_mask,single_mask]

end Xinghan.Plane
