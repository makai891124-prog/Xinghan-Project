import SpanningGoal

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
variable [Fintype V]

def red : Hue := (true,false)
def blue : Hue := (true,true)

def properBatch (K : Finset V) (b : V) (E : Finset (V × V)) :=
  (shadesAt K b).filter (unlike E)

def byList (E : Finset (V × V)) (i j : V) := (i,j) ∈ E

omit [Fintype V] in
lemma edge_list_iff : unlike E f ↔ Kempe.Proper (byList E) f :=
  ⟨fun h {i j} e => h (i,j) e,fun h e t => h (x:=e.1) (y:=e.2) t⟩

lemma batch_mem : f ∈ properBatch K b E ↔ staged K b f ∧ Kempe.Proper (byList E) f := by
  simp only [properBatch,shadesAt,Finset.mem_filter,Finset.mem_univ,true_and,edge_list_iff]

def colourRoute (E : Finset (V × V)) (a b : V) (v : Hue) (f : V → Hue) :=
  Kempe.Link (byList E) f white v a b

def siteCount (F : Tables V) (a : V) (v : Hue) := (F.filter (fun f => f a = v)).card

omit [Fintype V] in
lemma switch_read (f : V → Hue) (a : V) (u v : Hue) :
    Kempe.switchAt R f u v a a = v ↔ f a = u := by
  have go (g : V → Hue) (p : g a = u) : Kempe.switchAt R g u v a a = v := by
    have hit : Kempe.Link R g u v a a := .start (Or.inl p)
    rw [Kempe.switchAt,Kempe.paint_in hit,p,Kempe.flip_left]
  refine ⟨?_,go f⟩
  intro e
  have p : Kempe.Link R (Kempe.switchAt R f u v a) u v a a := .start (Or.inr e)
  have q := (Kempe.link_switchAt_iff R f u v a a a).mp p
  rw [Kempe.switchAt,Kempe.paint_in q,Kempe.flip_eq_iff,Kempe.flip_right] at e
  exact e

omit [Fintype V] in
lemma equal_by_switch {F : Tables V} (h : ∀ f ∈ F, Kempe.switchAt R f u v a ∈ F) :
    siteCount F a u = siteCount F a v := by
  let s := fun f => Kempe.switchAt R f u v a
  have eq := stable_set F s (fun f => Kempe.switchAt_twice R f u v a) h
    (fun f => if f a = v then 1 else 0)
  simp only [s,switch_read] at eq
  simpa only [siteCount,Finset.card_filter] using eq

theorem other_names (nv : v ≠ black) (nu : u ≠ black)
    (wv : v ≠ white) (wu : u ≠ white) (a : V) :
    siteCount (properBatch K b E) a u = siteCount (properBatch K b E) a v := by
  apply equal_by_switch (R:=byList E)
  intro f hf
  obtain ⟨s,g⟩ := batch_mem.mp hf
  refine batch_mem.mpr ⟨⟨?_,?_⟩,Kempe.switchAt_proper g _ _ _⟩
  · exact (Kempe.outside_paint_iff wu wv _ _ _).mpr s.1
  · exact fun i => (Kempe.outside_paint_iff nu nv _ _ _).trans (s.2 _)

end Xinghan.Plane
