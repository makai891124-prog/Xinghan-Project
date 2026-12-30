import ThirdCoefficient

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
variable {T : Tables V} {Z : V → Prop} {M : V → Prop}
structure GapList (R : V → V → Prop) (x i : V) (E : Finset (V × V)) : Prop where
  sound : ∀ e ∈ E, R e.1 e.2
  missing : ∀ j k, R j k → (j,k) ∈ E ∨ (k,j) ∈ E ∨
    (j = x ∧ k = i) ∨ (j = i ∧ k = x)

def clearEdges (E : Finset (V × V)) (K : Finset V) :=
  E.filter (fun e => e.1 ∉ K ∧ e.2 ∉ K)

lemma clear_is_remnant (g : GapList R x i E) (u : x ∈ K) (v : i ∈ K) :
    Remnant R K (clearEdges E K) := by
  refine ⟨fun _ h => (Finset.mem_filter.mp h).2,fun _ h =>
    g.sound _ (Finset.mem_filter.mp h).1,?_⟩
  intro c d nc nd t
  rcases g.missing _ _ t with h|h|⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact .inl (Finset.mem_filter.mpr ⟨h,nc,nd⟩)
  · exact .inr (Finset.mem_filter.mpr ⟨h,nd,nc⟩)
  · exact False.elim (nc u)
  · exact False.elim (nc v)

lemma clear_link (r : colourRoute E a b red f) (h : staged K b f) :
    colourRoute (clearEdges E K) a b red f := by
  have d (j : V) (t : Kempe.Two f white red j) : j ∉ K := by
    intro k
    have w := (h.2 _).mpr k
    exact t.elim (fun m => two_tones (m.symm.trans w))
      (fun m => (by decide : red ≠ black) (m.symm.trans w))
  clear h
  induction r with
  | start t => exact .start t
  | @step y z u e t ih =>
    have ny := d y u.ends
    have nz := d z t
    apply ih.step _ t
    exact e.imp (fun q => Finset.mem_filter.mpr ⟨q,ny,nz⟩)
      (fun q => Finset.mem_filter.mpr ⟨q,nz,ny⟩)

variable [Fintype V]

theorem patch_with_mask (z : AroundEdge R S x i) (k : Shared (asGraph z.simple) x i a b)
    (ne : a ≠ b) (g : GapList R x i E)
    (p : thirdRow x i b Z M f) (h : unlike E f) (r : colourRoute E a b red f) :
    ProperOn R (patchEdge R x i f) := by
  let K := Finset.univ.filter (fun j => f j = black)
  have m : staged K b f := ⟨p.2.2.1,fun j => by simp [K]⟩
  have u := (m.2 x).mp p.1
  have v := (m.2 i).mp p.2.1
  have q : OnePair R x i K := by
    refine ⟨u,v,k.xi,?_⟩
    intro j h₁ l h₂ t
    have e := ((m.2 j).mpr h₁).trans ((m.2 l).mpr h₂).symm
    exact ((g.missing _ _ t).resolve_left (fun w => h _ w e)).resolve_left
      (fun w => h _ w e.symm)
  exact repair_fault z k ne (clear_is_remnant g u v) q m
    (fun _ t => h _ (Finset.mem_filter.mp t).1) (clear_link r m)

theorem repair_from_coefficient (z : AroundEdge R S x i)
    (k : Shared (asGraph z.simple) x i a b) (ne : a ≠ b) (g : GapList R x i E)
    (t : thirdCoeff E x i a b Z M ≠ 0) :
    ∃ f, unlike E f ∧ thirdRow x i b Z M f ∧
      colourRoute E a b red f ∧ ProperOn R (patchEdge R x i f) := by
  obtain ⟨f,h,p,r⟩ := coefficient_path t
  exact ⟨f,h,p,r,patch_with_mask z k ne g p h r⟩

end Xinghan.Plane
