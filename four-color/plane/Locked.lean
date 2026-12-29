import DropZero

noncomputable section
open FourColor FourColor.Hypermap Function
namespace Xinghan.Plane

open Classical Fin.CommRing
variable {D : Type} {G : Hypermap D}


variable [Fintype D]

def zeroDarts (k : D → Fifth) : Finset D := Finset.univ.filter (fun x => k x = 0)

def SmallZero (G : Hypermap D) (k : D → Fifth) : Prop :=
  ∀ z, Five G z → (zeroDarts k).card ≤ (zeroDarts z).card

theorem least_zero {c : D → Fifth} (hc : Five G c) :
    ∃ k, Five G k ∧ SmallZero G k := by
  let C := Finset.univ.filter (Five G)
  have ne : C.Nonempty := ⟨c,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hc⟩⟩
  obtain ⟨k,hk,hm⟩ := Finset.exists_min_image C (fun f => (zeroDarts f).card) ne
  exact ⟨k,(Finset.mem_filter.mp hk).2,fun z hz =>
    hm z (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hz⟩)⟩

/-- In an extremal record every zero face has to obstruct itself. A
    passage between two different zero faces cannot do duty in its place. -/
theorem self_passage (h : G.Plain) {c : D → Fifth} (hc : Five G c)
    (hm : SmallZero G c) {x : D} (hx : c x = 0) :
    ∃ a b, G.cface x a ∧ G.cface x b ∧ Passage G c a b := by
  let U := G.cface x
  have stable (i : D) : U (G.face i) ↔ U i :=
    ⟨fun p => connect_trans p (G.cfaceC.mp (fconnect1 G.face i)),
     fun p => connect_trans p (fconnect1 G.face i)⟩
  by_contra no
  have ban : ∀ a b, U a → U b → ¬Passage G c a b :=
    fun a b ha hb p => no ⟨a,b,ha,hb,p⟩
  let k := shiftZero G c U
  have spec (a : D) : a ∈ zeroDarts k ↔ a ∈ zeroDarts c ∧ ¬U a := by
    simp only [zeroDarts,Finset.mem_filter,Finset.mem_univ,true_and,k,zeros_after]
  have sub : zeroDarts k ⊆ zeroDarts c := fun i hi => ((spec i).mp hi).1
  have lt := Finset.card_lt_card ((Finset.ssubset_iff_of_subset sub).mpr
    ⟨x,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hx⟩,
      fun e => ((spec x).mp e).2 (connect_refl _)⟩)
  exact (Nat.not_lt_of_le (hm k (discharge_zero h hc stable ban))) lt

theorem relabel_passage (h : G.Plain) {c : D → Fifth} (hc : Five G c)
    (hm : SmallZero G c) {x : D} (hx : c x = 0) {f : Fifth → Fifth}
    (he : Injective f) (hz : f 0 = 0) :
    ∃ a b, G.cface x a ∧ G.cface x b ∧ Passage G (f ∘ c) a b := by
  have hf : Five G (f ∘ c) :=
    ⟨fun i e => hc.apart i (he e),fun i => congrArg f (hc.same i)⟩
  have hz' : zeroDarts (f ∘ c) = zeroDarts c := by
    ext i
    simp only [zeroDarts,Finset.mem_filter,Finset.mem_univ,true_and,comp_apply]
    exact ⟨fun e => he (e.trans hz.symm),fun e => (congrArg f e).trans hz⟩
  have hb : SmallZero G (f ∘ c) := by unfold SmallZero;rw [hz'];exact hm
  exact self_passage h hf hb ((congrArg f hx).trans hz)

end Xinghan.Plane
