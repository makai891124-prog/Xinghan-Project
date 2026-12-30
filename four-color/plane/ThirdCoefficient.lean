import BlockPalette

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
def requestList (x i a b : V) (Z M : V → Prop) (j : V) (u : Hue) : Prop :=
  ((j = x ∨ j = i) → u = black) ∧ ((j = a ∨ j = b) → u = white) ∧
  (Z j → ((u = black ∨ u = blue) ↔ M j))

lemma list_iff :
    (∀ j, requestList x i a b Z M j (f j)) ↔ thirdRow x i b Z M f ∧ f a = white := by
  constructor
  · intro p
    exact ⟨⟨(p x).1 (.inl rfl),(p i).1 (.inr rfl),(p b).2.1 (.inr rfl),
      fun j => (p j).2.2⟩,(p a).2.1 (.inl rfl)⟩
  · rintro ⟨⟨hx,hi,hb,t⟩,ha⟩ j
    refine ⟨?_,?_,t j⟩
    · rintro (rfl|rfl) <;> assumption
    · rintro (rfl|rfl) <;> assumption

variable [Fintype V]

theorem masked_product (H : Finset (V × V)) (x i a b : V) (Z M : V → Prop) :
    fixedSize H x i a b Z M = availableProduct H (requestList x i a b Z M) := by
  rw [←product_of_lists,fixedSize,siteCount,thirdTable,listedRows,Finset.filter_filter]
  congr 1
  ext f
  simp only [Finset.mem_filter,list_iff]

/-- A signed sum over edge sets connecting the two specified vertices.
    Its factors use intersections of allowed lists on the separate components. -/
def thirdCoeff (E : Finset (V × V)) (x i a b : V) (Z M : V → Prop) : ℤ :=
  ∑ H ∈ E.powerset, (-1 : ℤ)^H.card *
    (if connect (viaEdges H) a b then
       (availableProduct H (requestList x i a b Z M) : ℤ) else 0)

theorem third_identity (E : Finset (V × V)) (x i a b : V) (Z M : V → Prop) :
    thirdSignal E x i a b Z M = thirdCoeff E x i a b Z M := by
  rw [marked_inclusion,markedSum,thirdCoeff]
  simp only [masked_product]

theorem coefficient_path (t : thirdCoeff E x i a b Z M ≠ 0) :
    ∃ f, unlike E f ∧ thirdRow x i b Z M f ∧ colourRoute E a b red f :=
  third_path (by rwa [third_identity])

end Xinghan.Plane
