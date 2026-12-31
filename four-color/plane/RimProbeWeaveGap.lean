import RimProbeWeaveCross

noncomputable section
open FourColor FourColor.Hypermap Function
namespace Xinghan.Plane

namespace Frontier

open Classical Spin Pairing
variable {A N : Type} {K : Finset A} {L : N → N → Prop}
variable {start finish : A → N → Prop} {P : N → Prop} {i j : A}

/-- A letter may have several possible exits or entrances. For a gate
    either copy is available. For a demand these are singletons. -/
def passage (L : N → N → Prop) (start finish : A → N → Prop) (i j : A) :=
  ∃ a b, start i a ∧ finish j b ∧ connect L a b

def readyAt (K : Finset A) (start : A → N → Prop) (P : N → Prop) : Finset A :=
  K.filter fun i => ∀ a, start i a → P a

def reachedAt (K : Finset A) (finish : A → N → Prop) (P : N → Prop) : Finset A :=
  K.filter fun j => ∃ b, finish j b ∧ P b

lemma readyAt.mem : i ∈ readyAt K start P ↔ i ∈ K ∧ ∀ a, start i a → P a := by
  rw [readyAt,Finset.mem_filter]

lemma reachedAt.mem : i ∈ reachedAt K finish P ↔ i ∈ K ∧ ∃ b, finish i b ∧ P b := by
  rw [reachedAt,Finset.mem_filter]

def siteCover (L : N → N → Prop) (K : Finset A) (start finish : A → N → Prop) :=
  ∃ f : Equiv.Perm ↥K, ∀ i, passage L start finish i.val (f i).val

def siteTest (L : N → N → Prop) (K : Finset A) (start finish : A → N → Prop) :=
  ∀ P : N → Prop, obeys L P → (readyAt K start P).card ≤ (reachedAt K finish P).card
end Frontier

end Xinghan.Plane
