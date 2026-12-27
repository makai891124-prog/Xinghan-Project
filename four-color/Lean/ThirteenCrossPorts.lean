import ThirteenCrossGate

/-! 从共用的外部各连通分量分别恢复两端唯一的外邻点。 -/

namespace Xinghan.Joint.Crossing

open Classical
open Xinghan.Reduction
open Xinghan.Kempe (Walk Adj)
open Xinghan.Euler (degreeSum neighbors)
open Xinghan.Flux (Integrates)

variable {V : Type} {G H : Graph V} {x y a b c d e z w u v : V} {s l : List V}
  {A B K : V → Prop} {h : V → Bool} {W : V → V → Int}

open Xinghan.Shadow (Seat Ink next raw Chart)
open Xinghan.Shadow.Seat
open Xinghan.Fixed (Wheel Good)
open Xinghan.Kempe (Color Link Two)
open Xinghan.BitFiber (mask)
variable {Y : Seat → V} {f : Ink → Color} {d₁ d₂ : V → Color}

open Xinghan.Shadow.Ink
variable {I J M N : Graph V} {b₀ c₀ : Color}
variable {k m : Color} {F L R : V → Prop}
def spokeAt (G : Graph V) (d : V → Color) (m : Color) (x a : V) :=
  G.edge x a ∧ d a = m

def port (G : Graph V) (F L : V → Prop) (a : V) :=
  ∃ b, L b ∧ Walk G.edge F a b ∧ ∀ u, L u → Walk G.edge F a u → u = b

theorem last_leg (ok : Boundary.Proper G.edge d₁) (col : d₁ x = k)
    (p : Link G.edge d₁ k m x y) :
    y = x ∨ ∃ b, spokeAt G d₁ m x b ∧ Walk G.edge (fun i => i ≠ x ∧ Two d₁ k m i) b y := by
  induction p with
  | start => exact .inl rfl
  | @step a b _ edge hb ih =>
    by_cases t : b = x
    · exact .inl t
    rcases ih with rfl | ⟨i,hit,path⟩
    · have e := undirect edge
      have v : d₁ b = m := hb.resolve_left (fun h => ok a b e (col.trans h.symm))
      exact .inr ⟨b,⟨e,v⟩,.start ⟨t,hb⟩⟩
    exact .inr ⟨i,hit,path.step edge ⟨t,hb⟩⟩

theorem unique_leg (t : noBypass G d₁) (col : d₁ x = k) (cross : k.1 ≠ m.1)
    (ha : spokeAt G d₁ m x a) (hb : spokeAt G d₁ m x b)
    (p : Walk G.edge (fun i => i ≠ x ∧ Two d₁ k m i) a b) : a = b :=
  Classical.byContradiction fun n => t.fork ha.1 hb.1 n col ha.2 hb.2 cross p
    (fun _ h => h.1) (fun _ h => h.2)

theorem unique_port (ok : Boundary.Proper G.edge d₁) (t : noBypass G d₁)
    (root : rooted G (Two d₁ k m) s [z]) (mx : x ∈ s)
    (col : d₁ x = k) (cross : k.1 ≠ m.1) (ma : a ∈ s)
    (eq : ∀ i, F i ↔ i ≠ x ∧ Two d₁ k m i) (p : F a) :
    port G F (spokeAt G d₁ m x) a := by
  obtain ⟨n,c⟩ := (eq a).mp p
  have path := root.join mx ma (.inl col) c
  obtain ⟨b,hb,u⟩ := (last_leg ok col path).resolve_left n
  refine ⟨b,hb,reverse_walk (Fixed.stay_inside u fun i t => (eq i).mpr t.ends),?_⟩
  intro i hi w
  have d := Fixed.stay_inside w fun j r => (eq j).mp r.ends
  exact unique_leg t col cross hi hb ((reverse_walk d).append (reverse_walk u))

structure pairs (G : Graph V) (F L R : V → Prop) : Prop where
  toRight : ∀ a, L a → port G F R a
  toLeft : ∀ b, R b → port G F L b

theorem pairs.fixed (matchPair : pairs G F L R) (a₁ : L a) (a₂ : R a)
    (hb : R b) (path : Walk G.edge F a b) : b = a := by
  obtain ⟨i,_,_,uniq⟩ := matchPair.toRight a a₁
  exact (uniq b hb path).trans (uniq a a₂ (.start (reverse_walk path).ends)).symm

theorem pairs.disjoint (matchPair : pairs G F L R) (ha : L a) (hb : L b) (ne : a ≠ b)
    (p : Walk G.edge F a z) (q : Walk G.edge F b z) : False := by
  obtain ⟨i,hi,w,_⟩ := matchPair.toRight a ha
  obtain ⟨j,_,_,uniq⟩ := matchPair.toLeft i hi
  have wp := reverse_walk w
  exact ne ((uniq a ha wp).trans (uniq b hb ((wp.append p).append (reverse_walk q))).symm)

end Xinghan.Joint.Crossing
