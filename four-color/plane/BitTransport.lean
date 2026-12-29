import TenTicks

noncomputable section
open FourColor FourColor.Hypermap Function
namespace Xinghan.Plane

open Classical Fin.CommRing
variable {D : Type} {G : Hypermap D}

variable {u : D → Fifth} {s : D → Bool}


def swapRead (G : Hypermap D) (s : D → Bool) (x : D) : Bool := s x ^^ s (G.edge x)

lemma long_companion : ∀ a : Fifth, Long5 a → ¬ Long5 (-(a+a)) := by
  unfold Long5
  decide

lemma long_minority : ∀ a : Fifth, Long5 (-(a+a)) → ¬ Long5 a :=
  fun a h ha => long_companion a ha h

lemma off_repeat (hu : Flow5 G u) {x : D} (hx : ¬ repeated G u x)
    (hl : Long5 (u x)) : ¬Long5 (u (G.node x)) ∧ ¬Long5 (u (G.node (G.node x))) := by
  rcases linked_pair hu x with ⟨e,_⟩|⟨e,_⟩|⟨e,_⟩
  · exact (hx (Or.inl e)).elim
  · exact (hx (Or.inr e)).elim
  · have eq := rotate_sum (hu.node x)
    rw [←e] at eq
    rw [eq_neg_of_add_eq_zero_right eq] at hl
    rw [←e]
    have hn := long_minority _ hl
    exact ⟨hn,hn⟩

variable [Fintype D]

lemma swap_edge (h : G.Plain) (s : D → Bool) (x : D) :
    swapRead G s (G.edge x) = swapRead G s x := by
  rw [swapRead,swapRead,G.plain_eq h,Bool.xor_comm]

lemma swap_node (h : G.Cubic) (hs : SplitShort G u s) (x : D) :
    (swapRead G s x ^^ swapRead G s (G.node x)) = swapRead G s (G.node (G.node x)) := by
  have hb (x : D) : s (G.edge (G.node x)) = s x := by
    rw [← hs.face (G.edge (G.node x)),G.nodeK]
  have he : s (G.edge x) = s (G.node (G.node x)) := by
    have q := hb (G.node (G.node x))
    rwa [G.cubic_eq h] at q
  unfold swapRead
  rw [hb,hb,he]
  exact (show ∀ a b c : Bool, ((a ^^ c) ^^ (b ^^ a)) = (c ^^ b) by decide) _ _ _

omit [Fintype D] in
lemma swap_short (hs : SplitShort G u s) {x : D} (e : ¬Long5 (u x)) :
    swapRead G s x = true :=
  (show ∀ a b : Bool, b ≠ a → (a ^^ b) = true by decide) _ _ (hs.opposite x e)

lemma swap_lone (h : G.Cubic) (hu : Flow5 G u) (hs : SplitShort G u s) {x : D}
    (hl : Long5 (u x)) (hx : ¬ repeated G u x) : swapRead G s x = false := by
  have ⟨e,f⟩ := off_repeat hu hx hl
  have q := swap_node h hs x
  rw [swap_short hs e,swap_short hs f] at q
  exact (show ∀ b : Bool, (b ^^ true) = true → b = false by decide) _ q

lemma swap_partner (h : G.Cubic) (hu : Flow5 G u) (hs : SplitShort G u s) {x : D}
    (hl : Long5 (u x)) (hx : repeated G u x) :
    swapRead G s (partner G u x) = !(swapRead G s x) := by
  have n := swap_node h hs x
  rw [partner]
  split
  next e =>
    have q := hu.node x
    rw [←e] at q
    have ne : ¬Long5 (u (G.node (G.node x))) := by
      rw [eq_neg_of_add_eq_zero_right q]
      exact long_companion _ hl
    rw [swap_short hs ne] at n
    exact (show ∀ a b : Bool, (a ^^ b) = true → b = (!a) by decide) _ _ n
  next e =>
    have q := rotate_sum (rotate_sum (hu.node x))
    rw [←hx.resolve_left e] at q
    have ne : ¬Long5 (u (G.node x)) := by
      rw [eq_neg_of_add_eq_zero_right q]
      exact long_companion _ hl
    rw [swap_short hs ne] at n
    exact (show ∀ a b : Bool, (a ^^ true) = b → b = (!a) by decide) _ _ n

end Xinghan.Plane
