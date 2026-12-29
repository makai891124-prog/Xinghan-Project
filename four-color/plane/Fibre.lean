import FourColor.Jordan

noncomputable section
open FourColor FourColor.Hypermap Function
namespace Xinghan.Plane

open Classical
variable {D T : Type} {r : D → D → Prop} {R : D × T → D × T → Prop}


/-! Components of a finite relation. A cover can lift a path starting at
    any point in a fibre. If the component count is maximal, different
    points in the same fibre cannot be connected upstairs. -/
abbrev Parts (r : D → D → Prop) := ↥(Set.range (FourColor.comp r))

def block (r : D → D → Prop) (x : D) : Parts r := ⟨_, x, rfl⟩

lemma block_eq (hs : ConnectSym r) (x y : D) :
    block r x = block r y ↔ connect r x y := by
  rw [Subtype.ext_iff]
  exact comp_eq_iff hs

lemma block_surj (r : D → D → Prop) : Surjective (block r) := by
  rintro ⟨_,x,rfl⟩
  exact ⟨x,rfl⟩

lemma count_parts [Finite D] (r : D → D → Prop) [Fintype (Parts r)] :
    Fintype.card (Parts r) = nComp r Set.univ := by
  rw [nComp,Set.image_univ]
  exact Set.fintypeCard_eq_ncard (Set.range (FourColor.comp r))

lemma lift_path (step : ∀ x y, r x y → ∀ t : T, ∃ u, R (x,t) (y,u))
    {x y : D} (h : connect r x y) (t : T) :
    ∃ u, connect R (x,t) (y,u) := by
  induction h with
  | refl => exact ⟨t,connect_refl _⟩
  | tail _ e ih =>
    obtain ⟨v,hv⟩ := ih
    obtain ⟨w,hw⟩ := step _ _ e v
    exact ⟨w,connect_trans hv (connect_of_rel hw)⟩

def sectionAt (r : D → D → Prop) (x : D) : Parts r → D := fun z =>
  if z = block r x then x else surjInv (block_surj r) z

lemma section_right (r : D → D → Prop) (x : D) :
    RightInverse (sectionAt r x) (block r) := by
  intro z
  unfold sectionAt
  split
  next hz => exact hz.symm
  next => exact surjInv_eq (block_surj r) _

lemma section_at (r : D → D → Prop) (x : D) : sectionAt r x (block r x) = x := by
  simp [sectionAt]

lemma separate [Fintype D] [Fintype T] (hs : ConnectSym r) (hS : ConnectSym R)
    (step : ∀ x y, r x y → ∀ t : T, ∃ u, R (x,t) (y,u))
    (many : nComp r Set.univ * Fintype.card T ≤ nComp R Set.univ)
    (x : D) (a b : T) (h : connect R (x,a) (x,b)) : a = b := by
  let j := sectionAt r x
  have ri : RightInverse j (block r) := section_right r x
  let f : Parts r × T → Parts R := fun z => block R (j z.1,z.2)
  have onto : Surjective f := by
    intro w
    obtain ⟨⟨y,t⟩,rfl⟩ := block_surj R w
    have hy : connect r y (j (block r y)) := (block_eq hs _ _).mp (ri _).symm
    obtain ⟨v,hv⟩ := lift_path step hy t
    exact ⟨(block r y,v),((block_eq hS _ _).mpr hv).symm⟩
  have inj : Injective f := by
    apply ((Fintype.bijective_iff_surjective_and_card f).mpr ⟨onto,?_⟩).1
    refine le_antisymm ?_ (Fintype.card_le_of_surjective f onto)
    rw [Fintype.card_prod,count_parts,count_parts]
    exact many
  have hf : f (block r x,a) = f (block r x,b) := by
    simp only [f,j,section_at]
    exact (block_eq hS _ _).mpr h
  exact congrArg Prod.snd (inj hf)

lemma next_state [Fintype D] [Fintype T] [Nonempty T]
    (hs : ConnectSym r) (hS : ConnectSym R)
    (step : ∀ x y, r x y → ∀ t : T, ∃ u, R (x,t) (y,u))
    (many : nComp r Set.univ * Fintype.card T ≤ nComp R Set.univ) :
    ∃ s : D → T, ∀ x y u, r x y → R (x,s x) (y,u) → u = s y := by
  let j := surjInv (block_surj r)
  let t := Classical.arbitrary T
  have reach (x : D) : ∃ w : T, connect R (j (block r x),t) (x,w) := by
    apply lift_path step
    exact (block_eq hs _ _).mp (surjInv_eq (block_surj r) _)
  choose s h using reach
  refine ⟨s, ?_⟩
  intro x y u hxy hu
  apply separate hs hS step many y
  have hx := connect_trans (h x) (connect_of_rel hu)
  rw [(block_eq hs _ _).mpr (connect_of_rel hxy)] at hx
  exact connect_trans (hS _ _ hx) (h y)

end Xinghan.Plane
