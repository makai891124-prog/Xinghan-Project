import CutAreas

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

def tintArea (P : V → Prop) (v : Hue) (f : V → Hue) (j : V) :=
  if P j then Equiv.swap v white (f j) else f j

lemma area_twice (P : V → Prop) (v : Hue) (f : V → Hue) :
    tintArea P v (tintArea P v f) = f := by
  funext j
  simp only [tintArea]
  split <;> simp only [Equiv.swap_apply_self]

lemma tint_closed (m : staged K b f) (p : joined H f) (o : closedArea K b H P) (n : v ≠ black) :
    staged K b (tintArea P v f) ∧ joined H (tintArea P v f) := by
  refine ⟨⟨(ite_eq_right o.1).trans m.1,?_⟩,?_⟩
  · intro j
    rw [tintArea,← m.2]
    split
    · have e := Equiv.swap_apply_of_ne_of_ne (Ne.symm n) (Ne.symm two_tones)
      exact ⟨fun t => (Equiv.swap v white).injective (t.trans e.symm),
        fun t => (congrArg (Equiv.swap v white) t).trans e⟩
    · rfl
  · intro e he
    rw [tintArea,tintArea,p _ he,o.2.2 _ he]

variable [Fintype V]

lemma join_mem : f ∈ (shadesAt K b).filter (joined H) ↔ staged K b f ∧ joined H f := by
  simp only [shadesAt,Finset.mem_filter,Finset.mem_univ,true_and]

theorem split_count (o : closedArea K b H P) (pi : P i) :
    3 ∣ ((shadesAt K b).filter (joined H)).card := by
  let F := (shadesAt K b).filter (joined H)
  let T := F.filter fun f => f i = white
  let L := (Finset.univ : Finset Hue).erase black
  have fixed (f : V → Hue) (hf : f ∈ F) : f i ≠ black :=
    mt (((join_mem.mp hf).1.2 i).mp) (o.2.1 i pi)
  have stays (f : V → Hue) (hf : f ∈ F) (v : Hue) (n : v ≠ black) :
      tintArea P v f ∈ F :=
    join_mem.mpr (tint_closed (join_mem.mp hf).1 (join_mem.mp hf).2 o n)
  have count : F.card = (L ×ˢ T).card := by
    apply Finset.card_bij (fun f _ => (f i,tintArea P (f i) f))
    · intro f hf
      have n := fixed _ hf
      refine Finset.mem_product.mpr ⟨Finset.mem_erase.mpr ⟨n,Finset.mem_univ _⟩,
        Finset.mem_filter.mpr ⟨stays _ hf _ n,?_⟩⟩
      change tintArea P (f i) f i = white
      rw [tintArea,ite_eq_left pi,Equiv.swap_apply_left]
    · intro f hf g hg e
      obtain ⟨q,t⟩ := Prod.mk.inj e
      rw [q] at t
      exact (area_twice P (g i) f).symm.trans
        ((congrArg (tintArea P (g i)) t).trans (area_twice _ _ _))
    · rintro ⟨v,g⟩ h
      obtain ⟨m,n⟩ := Finset.mem_product.mp h
      obtain ⟨hg,e⟩ := Finset.mem_filter.mp n
      refine ⟨tintArea P v g,stays _ hg _ (Finset.mem_erase.mp m).1,?_⟩
      change g i = white at e
      have q : tintArea P v g i = v := by
        rw [tintArea,ite_eq_left pi,e,Equiv.swap_apply_right]
      change (tintArea P v g i,tintArea P (tintArea P v g i) (tintArea P v g)) = (v,g)
      rw [q,area_twice]
  rw [Finset.card_product,show L.card = 3 by decide] at count
  exact ⟨T.card,count⟩

end Xinghan.Plane
