import ThirteenCoverResult

/-! 试验行可重排，真子图上的线性读数可沿原边保留。 -/

namespace Xinghan.Joint.Insert

open Classical
open Xinghan.Reduction
open Xinghan.Kempe (Walk Adj)
open Xinghan.Ten (Edge Face sides)
open Xinghan.Joint.Stream

variable {V : Type} {G H : Graph V} {x y z a b c d e u v w i j : V} {s l : List V}
variable {A B C D E F L N : List (Edge V)} {S T U : V → Prop} {P : List (Edge V) → Prop}
variable {W : V → V → Int}

open Xinghan.Joint.Periphery Xinghan.Joint.Collapse Xinghan.Joint.Excursion
open Xinghan.Joint.FillRim (triangular)
variable {K M R : V → Prop} {m n : V}

open Xinghan.Joint.Meetings
open Xinghan.Joint.Crossing (skew)
open Xinghan.Flux (Integrates)
variable {rows : List (List (Edge V))}
open Xinghan.Joint.Cover
open Xinghan.Joint.FillRim (addEdge add_support)
variable {fs ts us : List (functional V)} {f g q : functional V} {I J : fieldOf V} {o : V}

theorem rearrange (p : atlas G fs) (k : fs.Perm ts) : atlas G ts := by
  refine ⟨fun f m => p.ok _ (k.mem_iff.mpr m),?_,?_⟩
  · intro i j
    rw [←mass_perm k]
    exact p.load _ _
  intro W w b
  rw [←mass_perm k]
  exact p.find W w b

theorem enlarge (h : ∀ a b, G.edge a b → H.edge a b) (l : valid G f) :
    valid H f :=
  ⟨l.lin,l.zero,fun w v k => l.on w v (fun _ _ e => k _ _ (h _ _ e))⟩

theorem ignore_edge (e : ¬G.edge x y) (m : G.edge i j) : unitEdge x y i j = 0 := by
  have a : ¬(i = x ∧ j = y) := by rintro ⟨rfl,rfl⟩; contradiction
  have b : ¬(j = x ∧ i = y) := by rintro ⟨rfl,rfl⟩; exact e (G.symm m)
  simp [unitEdge,unitOf,a,b]

theorem absent (t : valid G f) (e : ¬G.edge x y) : f (unitEdge x y) = 0 := by
  apply t.clear (unit_skew x y)
  refine ⟨fun _ => 0,?_⟩
  intro i j m
  rw [ignore_edge e m,Int.sub_self]

theorem empty_mass {α : Type} {l : List α} {p : α → Nat} (k : ∀ t ∈ l, p t = 0) :
    mass l p = 0 := by
  induction l with
  | nil => rfl
  | cons t l ih =>
    rw [mass_cons,k t List.mem_cons_self,ih (fun _ m => k _ (List.mem_cons_of_mem _ m)),Nat.add_zero]

theorem no_load (t : ∀ r ∈ fs, valid G r) (e : ¬G.edge x y) :
    mass fs (fun r => (r (unitEdge x y)).natAbs) = 0 :=
  empty_mass (fun _ m => by rw [absent (t _ m) e]; rfl)

end Xinghan.Joint.Insert
