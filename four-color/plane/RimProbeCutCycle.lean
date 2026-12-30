import RimProbeCutChain

noncomputable section
open FourColor FourColor.Hypermap Function
namespace Xinghan.Plane

namespace Frontier


open Classical
variable {V : Type} {R L : V → V → Prop} {x : V} {n : ℕ} {u : Fin n → V}
variable {a b c d i j k l : Fin n}

variable {K B S : Finset V} {v w y : V}

variable {U W : Finset V} {t : V}

variable {a₁ b₁ c₁ d₁ e₁ : V}

def cutSlots (x v w y t : V) : Fin 5 → V
  | 0 => x
  | 1 => v
  | 2 => w
  | 3 => y
  | 4 => t

lemma cut_image (x v w y t : V) : pentSet (cutSlots x v w y t) = {x,v,w,y,t} := by
  ext i
  simp only [Finset.mem_insert,Finset.mem_singleton]
  constructor
  · intro h
    obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp h
    match j with
    | 0 => exact .inl rfl
    | 1 => exact .inr (.inl rfl)
    | 2 => exact .inr (.inr (.inl rfl))
    | 3 => exact .inr (.inr (.inr (.inl rfl)))
    | 4 => exact .inr (.inr (.inr (.inr rfl)))
  have p := in_pent (cutSlots x v w y t)
  rintro (rfl|rfl|rfl|rfl|rfl)
  · exact p 0
  · exact p 1
  · exact p 2
  · exact p 3
  exact p 4

variable [Fintype V]

lemma SmallCut.cycle (h : SmallCut R K) (z : MaximalNet R S) :
    ∃ p, FiveBand R p ∧ pentSet p = K := by
  obtain ⟨x,m⟩ := Finset.card_pos.mp (show 0 < K.card by rw [h.size]; decide)
  obtain ⟨v,w,y,t,c,e,f,g,a,b⟩ := h.chain z m
  let p := cutSlots x v w y t
  have s : pentSet p = K := (cut_image _ _ _ _ _).trans c.symm
  have card : (Finset.univ.image p).card = (Finset.univ : Finset (Fin 5)).card :=
    (congrArg Finset.card s).trans (h.size.trans (by simp))
  refine ⟨p,⟨?_,?_⟩,s⟩
  · intro i j r
    exact Finset.card_image_iff.mp card (Finset.mem_univ _) (Finset.mem_univ _) r
  intro i
  match i with
  | 0 => exact e
  | 1 => exact f
  | 2 => exact g
  | 3 => exact a
  | 4 => exact b

theorem MaximalNet.fence_five (z : MaximalNet R S) (ks : K ⊆ S) (k : K.card ≤ 5)
    (c : separatedBy R S K) : ∃ p, FiveBand R p ∧ pentSet p = K := by
  have m : ¬K.card ≤ 4 := fun t => z.five_connected ks t c
  have tight : exactFence R S K := by
    intro J sub
    have d := Finset.card_lt_card sub
    exact z.five_connected (sub.1.trans ks) (by omega)
  have h : SmallCut R K := ⟨z.simple,by omega,fun _ i => z.separator_degree tight c i,
    fun _ i => separator_no_three z.toCriticalNet tight c i⟩
  exact h.cycle z

end Frontier

end Xinghan.Plane
