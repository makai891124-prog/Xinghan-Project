import TreeMount

noncomputable section
open FourColor FourColor.Hypermap Function
namespace Xinghan.Plane

open Classical

namespace Canopy

open Shape
variable {l r T U : Shape} {a b c : Digit}

variable {A B C L M N : Shape} {i j k m n : ℕ} {s t w : List ℕ} {x y z : List Digit}

variable {V W S : Finset (List Digit)} {G : Finset Shape}

open Socket
variable {P Q : Socket} {o z₁ z₂ : List Digit}

variable {R H Z : Shape} {F Gs Fs Ks : List Shape}
variable {u v y₁ y₂ p q e f g : List Digit} {d : Digit}


def seamList (P : Socket) (F : List Shape) (m : ℕ) :=
  List.replicate (earlier P) leaf ++ F ++ List.replicate m leaf

lemma seam_cut (h : ForestRun (seamList P F m) u x) :
    ∃ p y q v, u = p ++ v ++ q ∧ x = p ++ y ++ q ∧
    p.length = earlier P ∧ q.length = m ∧ ForestRun F v y := by
  obtain ⟨a,q,b,z,h₁,h₂,i,j⟩ := forest_cut h
  obtain ⟨p,v,t,y,rfl,rfl,h₃,k⟩ := forest_cut i
  obtain ⟨rfl,l⟩ := forest_tips.mp h₃
  obtain ⟨rfl,r⟩ := forest_tips.mp j
  exact ⟨_,_,_,_,h₁,h₂,l,r,k⟩

lemma seam_fit (s : p.length = earlier P) (t : q.length = m) (h : ForestRun F v y) :
    ForestRun (seamList P F m) (p ++ v ++ q) (p ++ y ++ q) :=
  forest_cat (forest_cat (forest_tips.mpr ⟨rfl,s⟩) h) (forest_tips.mpr ⟨rfl,t⟩)

/-- This identifies two arcs of a single pair. The upper arc has one
    root. On the other side any number of adjacent subtrees may occur. -/
structure Seam (P : Socket) (A R U : Shape) (F : List Shape) (m : ℕ) : Prop where
  attach : Graft R (seamList P F m) U
  wide : width F = deg A + 1
  room : earlier P + m = deg (fit P leaf)

theorem seam_degree (h : Seam P A R U F m) :
    deg R + 1 = deg (fit P leaf) + F.length ∧ deg (fit P A) = deg U := by
  obtain ⟨a,b⟩ := graft_size h.attach
  simp only [seamList,List.length_append,List.length_replicate,width_join,width_tips,h.wide] at a b
  rw [fit_deg P A]
  have e := h.room
  omega

def InsideOpen (A : Shape) (F : List Shape) (u : List Digit) (a : Digit) :=
  ∃ x, Run A x a ∧ ForestRun F u x

def OutsideOpen (P : Socket) (R : Shape) (u : List Digit) (a : Digit) :=
  ∃ p q b, p.length = earlier P ∧
    Run (fit P leaf) (p ++ [a] ++ q) b ∧ Run R (p ++ u ++ q) b

lemma outside_length (j : OutsideOpen P R u a) (h : earlier P + m = deg (fit P leaf)) :
    ∃ p q b, p.length = earlier P ∧ q.length = m ∧
      Run (fit P leaf) (p ++ [a] ++ q) b ∧ Run R (p ++ u ++ q) b := by
  obtain ⟨p,q,b,l,r,s⟩ := j
  have g := card_run r
  simp only [List.length_append,List.length_singleton] at g
  exact ⟨p,q,b,l,by omega,r,s⟩

end Canopy

end Xinghan.Plane
