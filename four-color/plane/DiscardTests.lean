import Sheltered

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

lemma rewalk (h : ExtraTests E H a b) (p : touchesAll E P) (l : Kempe.Walk (byList H) P a b) :
    Kempe.Walk (byList E) P a b := by
  let U := Kempe.Walk (byList E) P a
  have q : heldStill E P U :=
    fun _ _ e u v => ⟨fun w => w.step e v,fun w => w.step e.symm u⟩
  have first {i : V} (w : Kempe.Walk (byList H) P a i) : P a := by
    induction w with
    | start t => exact t
    | step _ _ _ ih => exact ih
  have m := extra_still h p q (first l) l.ends
  have use_path {i : V} (w : Kempe.Walk (byList H) P a i) : U i := by
    induction w with
    | start t => exact .start t
    | step w e t ih => exact (m _ _ e w.ends t).mp ih
  exact use_path l

lemma two_touch (d : dry K E) (m : staged K b f) (p : unlike E f) :
    touchesAll E (Kempe.Two f white red) := by
  have shade (v : Hue) : v ≠ black → ¬ (v = white ∨ v = red) → v = blue := by
    rcases v with ⟨_ | _,_ | _⟩ <;> decide
  have t (x y : V) (e : (x,y) ∈ E) : Kempe.Two f white red x ∨ Kempe.Two f white red y := by
    apply Classical.byContradiction
    intro no
    obtain ⟨qx,qy⟩ := d _ e
    have hx := shade (f x) (mt (m.2 x).mp qx) (fun j => no (.inl j))
    have hy := shade (f y) (mt (m.2 y).mp qy) (fun j => no (.inr j))
    exact p (x,y) e (hx.trans hy.symm)
  intro x y e
  exact e.elim (t x y) (fun k => (t y x k).symm)

theorem discard_tests (h : ExtraTests E H a b) (d : dry K E) (m : staged K b f)
    (p : unlike H f) (l : colourRoute H a b red f) : unlike E f ∧ colourRoute E a b red f := by
  have u : unlike E f := fun _ e => p _ (h.incl e)
  exact ⟨u,rewalk h (two_touch d m u) l⟩

theorem repair_with_tests [Fintype V] (z : AroundEdge R S x i)
    (k : Shared (asGraph z.simple) x i a b) (ne : a ≠ b) (p : OnePair R x i K)
    (edges : Remnant R K E) (h : ExtraTests E H a b) (d : dry K H)
    (signal : spanSum K b H ≠ 0) :
    ∃ f ∈ properBatch K b H, colourRoute E a b red f ∧ ProperOn R (patchEdge R x i f) := by
  have ha := neighbour_clear p k.xa (z.simple.diff _ _ k.ia)
  have hb := neighbour_clear p k.xb (z.simple.diff _ _ k.ib)
  obtain ⟨f,hf,t⟩ := link_from_sum ha hb d (v:=red) (by decide) (by decide) signal
  obtain ⟨m,g⟩ := batch_mem.mp hf
  obtain ⟨u,l⟩ := discard_tests h edges.outside m (edge_list_iff.mpr g) t
  exact ⟨f,hf,l,repair_fault z k ne edges p m u l⟩

end Xinghan.Plane
