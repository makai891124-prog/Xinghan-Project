import FivePlane

noncomputable section
open FourColor FourColor.Hypermap Function
namespace Xinghan.Plane

open Classical
variable {V D : Type} {R : V → V → Prop} {G : Hypermap D} {k : D → V}


variable {S : Finset V}

structure CriticalNet (R : V → V → Prop) (S : Finset V) : Prop where
  simple : Neighbours R
  drawn : Drawn R
  names : CoversNames R S
  failure : ¬ CanUse R Quad
  smaller : ∀ {T : Finset V}, T ⊂ S → ∀ {L}, Neighbours L → Drawn L → CoversNames L T →
    CanUse L Quad

theorem descend_net (hr : Neighbours R) (hg : Drawn R) (hs : CoversNames R S)
    (bad : ¬ CanUse R Quad) : ∃ (L : V → V → Prop) (T : Finset V), CriticalNet L T := by
  induction S using Finset.strongInductionOn generalizing R with
  | _ S ih =>
    by_contra no
    apply no
    refine ⟨R,S,hr,hg,hs,bad,?_⟩
    intro T ht L hl hp hc
    by_contra n
    exact no (ih T ht hl hp hc n)

lemma net_nonempty (k : CriticalNet R S) : S.Nonempty := by
  by_contra no
  exact k.failure ⟨fun _ => 0,fun i j e => False.elim (no ⟨i,(k.names _ _ e).1⟩)⟩

lemma on_omission (k : CriticalNet R S) {x : V} (hx : x ∈ S) :
    CanUse (omitAt R x) Quad := by
  obtain ⟨hh,hw,hk⟩ := omit_smaller k.simple k.drawn k.names x
  exact k.smaller (Finset.erase_ssubset hx) hh hw hk

theorem on_identification (k : CriticalNet R S) {x a b : V} (hx : x ∈ S)
    (ha : a ∈ friends R S x) (hb : b ∈ friends R S x)
    (ne : a ≠ b) (gap : ¬R a b) :
    ∃ f : V → Quad, ProperOn (omitAt R x) f ∧ f a = f b := by
  obtain ⟨hh,hw,hk⟩ := two_reductions k.simple k.drawn k.names (friend_mem.mp ha).2
    (friend_mem.mp hb).2 ne
  exact repeat_neighbour k.simple gap (k.smaller (Finset.erase_ssubset hx) hh hw hk)

theorem at_least_four (k : CriticalNet R S) {x : V} (hx : x ∈ S) :
    4 ≤ (friends R S x).card := by
  by_contra low
  exact k.failure (save_zero k.simple k.names (lt_of_not_ge low) (on_omission k hx))

theorem cover_four (k : CriticalNet R S) {x : V}
    {f : V → Quad} (hf : ProperOn (omitAt R x) f) (a : Quad) :
    ∃ y ∈ friends R S x, f y = a := by
  by_contra no
  let _ : DecidableEq Quad := fun i j => Classical.propDecidable (i = j)
  exact k.failure ⟨_,restore_vertex k.simple k.names hf (a:=a)
    (fun e => no (Finset.mem_image.mp e))⟩

end Xinghan.Plane
