import TwelveSites

noncomputable section
open FourColor FourColor.Hypermap Function
namespace Xinghan.Plane

open Classical
variable {V D : Type} {R : V → V → Prop} {G : Hypermap D} {k : D → V}


def numberFour : Color → Quad
  | Color0 => 0
  | Color1 => 1
  | Color2 => 2
  | Color3 => 3

lemma numbered : Injective numberFour := by
  intro a b
  cases a <;> cases b <;> decide

variable {S : Finset V} [Fintype D]

theorem read_faces (h : Drawing G k R) (hc : G.FourColorable) : CanUse R Quad := by
  obtain ⟨c,hc⟩ := hc
  let f := fun v : V => if e : ∃ i, k i = v then numberFour (c e.choose) else 0
  have equal {i j : D} (p : G.cface i j) : c j = c i := by
    induction p with
    | refl => rfl
    | tail _ e ih => rw [←e,hc.2,ih]
  have same (i : D) : f (k i) = numberFour (c i) := by
    have e : ∃ j, k j = k i := ⟨i,rfl⟩
    unfold f
    rw [dite_eq_left e]
    exact congrArg numberFour (equal ((h.region _ _).mp e.choose_spec.symm))
  refine ⟨f,fun a b e => ?_⟩
  obtain ⟨i,rfl,rfl⟩ := h.edge a b e
  rw [same,same]
  exact fun t => hc.1 i (numbered t.symm)

def singleFace (k : D → V) (x : V) (f : V → Quad) (i : D) : Fifth :=
  if k i = x then 0 else (f (k i)).succ

omit [Fintype D] in
lemma single_test (k : D → V) (x : V) (f : V → Quad) (i : D) :
    singleFace k x f i = 0 ↔ k i = x := by
  unfold singleFace
  split
  next h => exact iff_of_true rfl h
  next h => exact iff_of_false (Fin.succ_ne_zero _) h

theorem make_single (hr : Neighbours R) (h : Drawing G k R) (m : Economical G R)
    {x : V} {f : V → Quad} (hf : ProperOn (omitAt R x) f) :
    Five G (singleFace k x f) := by
  constructor
  · intro i
    have edge := all_live hr h m i
    have ne := hr.diff _ _ edge
    by_cases a : k i = x
    · have t := (single_test k x f i).mpr a
      rw [t,ne_eq,single_test]
      exact fun e => ne (a.trans e.symm)
    by_cases b : k (G.edge i) = x
    · rw [(single_test k x f _).mpr b,ne_eq,eq_comm,single_test]
      exact a
    rw [singleFace,singleFace,ite_eq_right a,ite_eq_right b]
    exact fun t => hf _ _ ⟨a,b,edge⟩ (Fin.succ_inj.mp t.symm)
  · intro i
    unfold singleFace
    rw [drawing_face h]

theorem lock_order (z : CriticalNet R S) (h : Drawing G k R) (m : Economical G R)
    {x : V} {f : V → Quad} (hf : ProperOn (omitAt R x) f)
    {q : Fifth → Fifth} (hq : Injective q) (q0 : q 0 = 0) :
    ∃ i j, k i = x ∧ k j = x ∧ Passage G (q ∘ singleFace k x f) i j := by
  have hc := make_single z.simple h m hf
  have he : Five G (q ∘ singleFace k x f) :=
    ⟨fun i e => hc.apart i (hq e),fun i => congrArg q (hc.same i)⟩
  have pin {i : D} (e : (q ∘ singleFace k x f) i = 0) : k i = x :=
    (single_test _ _ _ _).mp (hq (e.trans q0.symm))
  have once : ∀ i j, (q ∘ singleFace k x f) i = 0 → (q ∘ singleFace k x f) j = 0 →
      G.cface i j := fun _ _ a b => (h.region _ _).mp ((pin a).trans (pin b).symm)
  have plain := simple_edge z.simple h m
  by_contra no
  apply z.failure
  apply read_faces h
  apply minty_colour plain he
  apply (fixed_zero plain he once).mpr
  exact fun i j p => no ⟨i,j,pin p.1,pin p.2.1,p⟩

end Xinghan.Plane
