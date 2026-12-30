import SpanningCount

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

structure OnePair (R : V → V → Prop) (x i : V) (K : Finset V) : Prop where
  left : x ∈ K
  right : i ∈ K
  edge : R x i
  only : ∀ j ∈ K, ∀ l ∈ K, R j l → (j = x ∧ l = i) ∨ (j = i ∧ l = x)

structure Remnant (R : V → V → Prop) (K : Finset V) (E : Finset (V × V)) : Prop where
  outside : dry K E
  sound : ∀ e ∈ E, R e.1 e.2
  full : ∀ u v, u ∉ K → v ∉ K → R u v → (u,v) ∈ E ∨ (v,u) ∈ E

lemma neighbour_clear (p : OnePair R x i K) (e : R x b) (ne : i ≠ b) : b ∉ K := by
  intro hb
  rcases p.only _ p.left _ hb e with ⟨_,bi⟩|⟨rfl,rfl⟩
  · exact ne bi.symm
  · exact ne rfl

lemma records_iff (p : OnePair A.edge x i K) (e : Remnant A.edge K E)
    (s : staged K b f) : unlike E f ↔ carries A x i f := by
  have xi := (undirected_graph A).diff _ _ p.edge
  constructor
  · intro valid
    refine ⟨?_,?_⟩
    · rintro j l ⟨r,n,m⟩ t
      by_cases a : j ∈ K
      · have b := (s.2 _).mp (t.symm.trans ((s.2 j).mpr a))
        exact (p.only _ a _ b r).elim (fun x => n x.1) (fun x => m x.2)
      have c : l ∉ K := fun b => a ((s.2 _).mp (t.trans ((s.2 l).mpr b)))
      rcases e.full j l a c r with q|q
      · exact valid _ q t
      · exact valid _ q t.symm
    · intro j r t
      have b := (s.2 _).mp (t.trans ((s.2 i).mpr p.right))
      exact ((p.only _ p.left _ b r).resolve_right (fun e => xi e.1)).2
  · intro h t ht
    exact h.1 _ _ ⟨e.sound _ ht,fun m => (e.outside _ ht).1 (m.symm ▸ p.left),
      fun m => (e.outside _ ht).2 (m.symm ▸ p.left)⟩

variable [Fintype V]

theorem outside_family (z : CriticalNet R S) (k : Shared (asGraph z.simple) x i a b)
    (ne : a ≠ b) (p : OnePair R x i K) (e : Remnant R K E) :
    SideFamily (asGraph z.simple) x i a ((shadesAt K b).filter (unlike E)) := by
  let A := asGraph z.simple
  have fromRow (f : V → Hue) (hf : f ∈ (shadesAt K b).filter (unlike E)) :
      staged K b f ∧ carries A x i f := by
    obtain ⟨m,h⟩ := Finset.mem_filter.mp hf
    have s := (Finset.mem_filter.mp m).2
    exact ⟨s,(records_iff (A:=A) p e s).mp h⟩
  refine ⟨fun _ t => (fromRow _ t).2,?_⟩
  intro f hf v nv
  obtain ⟨s,h⟩ := fromRow _ hf
  obtain ⟨_,m,r,g⟩ := side_values z k ne h nv
  have ink := (s.2 i).mpr p.right
  have tt : staged K b (change R x f (f a) v a) := by
    refine ⟨m.trans s.1,?_⟩
    intro j
    rw [←s.2 j,← ink]
    exact r j
  exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,tt⟩,
    (records_iff (A:=A) p e tt).mpr g⟩

end Xinghan.Plane
