import ColourRoutes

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

lemma lift_channel (hr : Neighbours R) (edges : Remnant R K E)
    (px : f x = black) (nv : v ≠ black)
    (h : colourRoute E a b v f) : (f a = white ∨ f a = v) ∧ tied R x f white v a b := by
  have clean (j : V) (m : Kempe.Two f white v j) : twoAt x f white v j := by
    refine ⟨?_,m⟩
    intro e
    subst j
    exact m.elim (fun p => two_tones (p.symm.trans px)) (fun p => nv (p.symm.trans px))
  have valid : (f a = white ∨ f a = v) ∧ twoAt x f white v b ∧ tied R x f white v a b := by
    induction h with
    | start t => exact ⟨t,clean _ t,connect_refl _⟩
    | @step y z _ e t ih =>
      have k : R y z := e.elim (fun q => edges.sound (y,z) q)
        (fun q => hr.back _ _ (edges.sound (z,y) q))
      exact ⟨ih.1,clean _ t,connect_trans ih.2.2 (connect_of_rel ⟨k,ih.2.1,clean _ t⟩)⟩
  exact ⟨valid.1,valid.2.2⟩

lemma incompatible_paths (z : AroundEdge R S x i)
    (k : Shared (asGraph z.simple) x i a b) (ne : a ≠ b)
    (edges : Remnant R K E) (m : staged K b f) (p : OnePair R x i K)
    (h : colourRoute E a b red f) (r : R x y) (cy : f y = blue) :
    ¬ tied R x f black blue i y := by
  intro q
  have xi := (m.2 x).mpr p.left
  have ii := (m.2 i).mpr p.right
  obtain ⟨s,path⟩ := lift_channel z.simple edges xi (by decide) h
  apply edge_barrier z k.xi k.xa k.xb k.ia k.ib ne r (fun a => (by decide : blue ≠ black)
    (cy.symm.trans ((congrArg f a).trans ii))) (P:=twoAt x f white red)
    (Q:=twoAt x f black blue) ⟨(z.simple.diff _ _ k.xa).symm,s⟩
    ⟨(z.simple.diff _ _ r).symm,.inr cy⟩ (fun e => e.1 rfl) _ (fun e => e.1 rfl) _ path q
  · intro e
    exact e.2.elim (fun t => two_tones (t.symm.trans ii))
      (fun t => (by decide : red ≠ black) (t.symm.trans ii))
  · rintro j ⟨_,u|u⟩ ⟨_,v|v⟩
    · exact two_tones (u.symm.trans v)
    · exact (by decide : white ≠ blue) (u.symm.trans v)
    · exact (by decide : red ≠ black) (u.symm.trans v)
    · exact (by decide : red ≠ blue) (u.symm.trans v)

end Xinghan.Plane
