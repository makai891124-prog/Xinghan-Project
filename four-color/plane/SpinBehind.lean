import SpinFive

noncomputable section
open FourColor FourColor.Hypermap Function
namespace Xinghan.Plane

open Classical
variable {V D : Type} {R : V → V → Prop} {G : Hypermap D} {k : D → V}


namespace Spin

variable {a b c d i x y : V} {T : Tables V} {f g : V → Hue}

variable [Fintype V]

def band (R : V → V → Prop) (a b : V) (f : V → Hue) :=
  sameChain (allEdges R) (firstMap f) a b

def dark (R : V → V → Prop) (a b : V) (f : V → Hue) :=
  band R a b f ∧ (f a).1 = false

lemma dark_end (h : dark R a b f) : (f b).1 = false :=
  (chain_value (p:=firstMap f) h.1).symm.trans h.2

lemma no_cross (n : Kempe.Noncrossing R a c b i) (h : dark R a b f)
    (j : (f i).1 = true) : ¬band R i c f := by
  intro e
  have p := pair_link (f:=f) (fun _ _ e => via_all.mp e) h.1
  have q := pair_link (f:=f) (fun _ _ e => via_all.mp e) e
  rw [h.2] at p
  rw [j] at q
  apply n
  refine ⟨_,_,p,Kempe.reverse_link q,?_⟩
  rintro v (s|s) (t|t) <;> have := s.symm.trans t <;> contradiction

lemma light_behind (z : Pent R a c d b i) (m : Flexible (allEdges R) T)
    (full : ∀ g ∈ T, usesAll a c d b i g) (t : f ∈ T) (h : dark R a b f)
    (r : Bool) : f c = (true,r) ∨ f d = (true,r) := by
  by_contra bad
  have left := mt Or.inl bad
  have right := mt Or.inr bad
  have ax : f a ≠ (true,r) := fun e => Bool.false_ne_true (h.2.symm.trans (congrArg Prod.fst e))
  have bx : f b ≠ (true,r) := fun e =>
    Bool.false_ne_true ((dark_end h).symm.trans (congrArg Prod.fst e))
  have ix : f i = (true,r) :=
    ((((full f t _).resolve_left ax).resolve_left left).resolve_left right).resolve_left bx
  have j : (f i).1 = true := congrArg Prod.fst ix
  have eq : Equivalence (sameChain (allEdges R) (firstMap f)) :=
    symmetric_parts (fun _ _ u => u.symm)
  have ha : ¬band R i a f := fun e =>
    (Ne.symm Bool.false_ne_true) (j.symm.trans ((chain_value (p:=firstMap f) e).trans h.2))
  have hb : ¬band R i b f := fun e =>
    (Ne.symm Bool.false_ne_true) (j.symm.trans ((chain_value (p:=firstMap f) e).trans (dark_end h)))
  have hc := no_cross z.first h j
  have hd := no_cross z.last (show dark R b a f from ⟨eq.symm h.1,dark_end h⟩) j
  have k := full _ (m false f t (band R i · f) (fun _ _ u v => eq.trans v u)) (true,r)
  simp [untilAt,ha,hb,hc,hd,ix,show band R i i f from eq.refl i,invert,ax,bx,left,right] at k

lemma light_pair (z : Pent R a c d b i) (m : Flexible (allEdges R) T)
    (full : ∀ g ∈ T, usesAll a c d b i g) (t : f ∈ T) (h : dark R a b f) :
    (f c).1 = true ∧ (f d).1 = true := by
  have s := light_behind z m full t h
  rcases s false with p | p <;> rcases s true with q|q
  · have := p.symm.trans q
    contradiction
  · simp [p,q]
  · simp [p,q]
  · have := p.symm.trans q
    contradiction

end Spin

end Xinghan.Plane
