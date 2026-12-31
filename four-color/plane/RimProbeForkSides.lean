import RimProbeForkParity

noncomputable section
open FourColor FourColor.Hypermap Function
namespace Xinghan.Plane

namespace Frontier

open Classical Spin
variable {V : Type} {E : Finset (V × V)} {S : Finset V} {R : V → V → Prop}
variable {m : V → ℕ} {x y : V → Bool} {f : V → Hue}

variable {a b c d i j : V} {L : V → V → Prop}

variable {e : S × S} {r w : S → Bool} {u v : S}

variable {P Q : V → Prop}


variable {A B C D : Finset V}


def nearShore (S : Finset V) (x y : V → Bool) (a : V) :=
  S.filter fun i => x a = x i ∧ y a = y i

def farShore (R : V → V → Prop) (S : Finset V) (x : V → Bool) (a c : V) :=
  S.filter fun j => reachBit R (acrossBit x a) c j = true

lemma nearShore.mem : i ∈ nearShore S x y a ↔ i ∈ S ∧ x a = x i ∧ y a = y i :=
  Finset.mem_filter

lemma farShore.mem : j ∈ farShore R S x a c ↔
    j ∈ S ∧ reachBit R (acrossBit x a) c j = true := Finset.mem_filter

lemma nearShore.apart (y : V → Bool) (l : acrossBit x a c) :
    Disjoint (nearShore S x y a) (farShore R S x a c) := by
  apply Finset.disjoint_left.mpr
  intro i h t
  exact (reachBit.stay l (farShore.mem.mp t).2) (nearShore.mem.mp h).2.1

lemma farShore.boundary (l : acrossBit x a c) (p : j ∈ farShore R S x a c)
    (k : i ∈ S \ (nearShore S x y a ∪ farShore R S x a c)) (t : R j i) :
    x a = x i ∧ y a ≠ y i := by
  obtain ⟨u,v⟩ := Finset.mem_sdiff.mp k
  have h : x a = x i := by
    by_contra m
    have q := (farShore.mem.mp p).2
    have e : insideEdge R (acrossBit x a) j i := ⟨t,reachBit.stay l q,m⟩
    exact v (Finset.mem_union_right _ (farShore.mem.mpr ⟨u,
      reachBit.yes.mpr (connect_trans (reachBit.yes.mp q) (connect_of_rel e))⟩))
  exact ⟨h, fun b => v (Finset.mem_union_left _ (nearShore.mem.mpr ⟨u,h,b⟩))⟩

def uniqueCross (R : V → V → Prop) (x y : V → Bool) (a b : V) :=
  ∀ i j, R i j → x a = x i → x a = x j → y a = y i → y a ≠ y j → i = a ∧ j = b

end Frontier

end Xinghan.Plane
