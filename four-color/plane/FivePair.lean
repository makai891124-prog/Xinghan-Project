import FiveLanes

noncomputable section
open FourColor FourColor.Hypermap Function
namespace Xinghan.Plane

open Classical Fin.CommRing
variable {D : Type} {G : Hypermap D}

variable {u : D → Fifth} {s : D → Bool}


def Duet (G : Hypermap D) (u : D → Fifth) (s : D → Bool) : Prop :=
  (∀ x, s x = true → repeated G u x) ∧
    ∀ x, repeated G u x → s (partner G u x) = !(s x)

lemma one_cycle {x y z : Bool} : oneOf x y z → oneOf y z x := by
  unfold oneOf
  exact (show ∀ x y z : Bool, oneOf x y z → oneOf y z x by unfold oneOf;decide) x y z

variable [Fintype D]

lemma partner_picked (hc : G.Cubic) (hu : Flow5 G u) (hm : Match5 G u s) : Duet G u s := by
  refine ⟨hm.use,?_⟩
  intro x hx
  have h0 := hm.node x
  rw [partner]
  split
  next he =>
    have hne : u (G.node x) ≠ u (G.node (G.node x)) :=
      (linked_pair hu x).elim (fun t => t.2)
        (fun t => t.elim (fun l => (l.2 he).elim) (fun l => (l.2 he).elim))
    have hn : s (G.node (G.node x)) = false := by
      apply Bool.eq_false_iff.mpr
      intro h
      have h1 := hm.use _ h
      rw [repeated,G.cubic_eq hc] at h1
      exact h1.elim (fun e => hne (he.symm.trans e.symm)) (fun e => hne e.symm)
    rw [hn] at h0
    exact (show ∀ a b, oneOf a b false → b = (!a) by unfold oneOf;decide) _ _ h0
  next he =>
    have hv := hx.resolve_left he
    have hn : s (G.node x) = false := by
      apply Bool.eq_false_iff.mpr
      intro h
      have h1 := hm.use _ h
      rw [repeated,G.cubic_eq hc] at h1
      exact h1.elim (fun e => he (hv.trans e.symm)) (fun e => he e.symm)
    rw [hn] at h0
    exact (show ∀ a b, oneOf a false b → b = (!a) by unfold oneOf;decide) _ _ h0

lemma at_pair (hc : G.Cubic) (hs : Duet G u s) (x : D) (e : u x = u (G.node x))
    (ne : u (G.node x) ≠ u (G.node (G.node x))) :
    oneOf (s x) (s (G.node x)) (s (G.node (G.node x))) := by
  have h := hs.2 x (Or.inl e)
  rw [partner,ite_eq_left e] at h
  have hf : s (G.node (G.node x)) = false := by
    apply Bool.eq_false_iff.mpr
    intro hv
    have ht := hs.1 _ hv
    rw [repeated,G.cubic_eq hc] at ht
    exact ht.elim (fun q => ne (e.symm.trans q.symm)) (fun q => ne q.symm)
  rw [h,hf]
  exact (show ∀ v, oneOf v (!v) false by unfold oneOf;decide) _

theorem exactly_one (hc : G.Cubic) (hu : Flow5 G u) (hs : Duet G u s) (x : D) :
    oneOf (s x) (s (G.node x)) (s (G.node (G.node x))) := by
  rcases linked_pair hu x with ⟨he,ne⟩|⟨he,ne⟩|⟨he,ne⟩
  · exact at_pair hc hs x he ne
  · have h := at_pair hc hs (G.node (G.node x))
    rw [G.cubic_eq hc] at h
    exact one_cycle (h he.symm ne)
  · have h := at_pair hc hs (G.node x)
    rw [G.cubic_eq hc] at h
    exact one_cycle (one_cycle (h he (fun t => ne (he.trans t).symm)))

theorem closed_port (h : G.PlainCubic) (hu : Flow5 G u) (x : Port G u) :
    startPort (fiveStep h.cubic) x ↔ ¬ repeated G u (G.edge x.val) := by
  constructor
  · intro hs hp
    let z : Port G u := ⟨_,hp⟩
    apply hs (oppositePort h.cubic z)
    rw [fiveStep,port_turn _ hu]
    exact G.plain_eq h.plain _
  · intro ne y hy
    apply ne
    rw [fiveStep] at hy
    have eq : G.edge x.val = (oppositePort h.cubic y).val := by
      rw [←hy,G.plain_eq h.plain]
    rw [eq]
    exact (oppositePort h.cubic y).property

end Xinghan.Plane
