import FiberTest

/-!
在同一张图上，以顶点集见证双色路，以一条实际边见证两分量之间的接触。
构造列表只依赖边、顶点表、指定的端点和边界读数，不调用任何着色存在性判定。
不同见证允许交叠；这里只取并集，绝不以见证数代替着色数。
-/

namespace Xinghan.BitFiber

open Xinghan.Boundary (Color Proper)
open Xinghan.Kempe (Walk Two)
open Classical

variable {V : Type} {E : V → V → Prop} {pin : V → Prop}
  {c d : V → Color} {u v : V}

open Xinghan.Kempe (Link Adj)
variable {l : List V}

def both (L M : List (Box V)) : List (Box V) :=
  L.flatMap fun A => M.map fun B i a => A i a ∧ B i a

theorem meet_iff (L M : List (Box V)) :
    Sieve.hit (both L M) Fits d ↔ Sieve.hit L Fits d ∧ Sieve.hit M Fits d := by
  constructor
  · rintro ⟨T,m,f⟩
    obtain ⟨A,j,h⟩ := List.mem_flatMap.mp m
    obtain ⟨B,k,rfl⟩ := List.mem_map.mp h
    exact ⟨⟨A,j,fun i => (f i).1⟩,⟨B,k,fun i => (f i).2⟩⟩
  · rintro ⟨⟨A,j,f⟩,⟨B,k,g⟩⟩
    exact ⟨_,List.mem_flatMap.mpr ⟨A,j,List.mem_map.mpr ⟨B,k,rfl⟩⟩,fun i => ⟨f i,g i⟩⟩

theorem some_iff {X : Type} (xs : List X) (f : X → List (Box V)) :
    Sieve.hit (xs.flatMap f) Fits d ↔ ∃ x ∈ xs, Sieve.hit (f x) Fits d := by
  constructor
  · rintro ⟨T,m,h⟩
    obtain ⟨x,j,k⟩ := List.mem_flatMap.mp m
    exact ⟨x,j,T,k,h⟩
  · rintro ⟨x,j,T,k,h⟩
    exact ⟨T,List.mem_flatMap.mpr ⟨x,j,k⟩,h⟩

noncomputable def roads (E : V → V → Prop) (l : List V) (a b : Color) (u v : V) :=
  (Sieve.restrictTo (Fixed.subRegions (u :: l)) (fun R => Walk E R u v)).map
    fun R i k => R i → k = a ∨ k = b

def EdgeTable (E : V → V → Prop) (l : List V) := ∀ i j, E i j → i ∈ l ∧ j ∈ l

theorem adj_mem (hs : EdgeTable E l) (e : Adj E u v) : u ∈ l ∧ v ∈ l :=
  e.elim (hs _ _) (fun h => (hs _ _ h).symm)

theorem roads_iff (hs : EdgeTable E l) (a b : Color) (u v : V) :
    Sieve.hit (roads E l a b u v) Fits d ↔ Link E d a b u v := by
  constructor
  · rintro ⟨T,m,h⟩
    obtain ⟨R,j,rfl⟩ := List.mem_map.mp m
    exact Fixed.stay_inside (Clauses.mem_restrict.mp j).2 (fun i w => h i w.ends)
  · intro path
    let R := fun i => i ∈ u :: l ∧ Two d a b i
    have m : R ∈ Fixed.subRegions (u :: l) := Fixed.subRegions_mem (fun _ h => h.1)
    have w : Walk E R u v := by
      refine Fixed.stay_inside path (fun i k => ⟨?_,k.ends⟩)
      cases k with
      | start => simp
      | step _ e _ => exact List.mem_cons_of_mem _ (adj_mem hs e).2
    exact ⟨_,List.mem_map.mpr ⟨R,Clauses.mem_restrict.mpr ⟨m,w⟩,rfl⟩,fun _ h => h.2⟩

def endsAt (i j : V) (a b : Color) : List (Box V) :=
  [fun u k => (u = i → k = a) ∧ (u = j → k = b)]

theorem ends_iff (i j : V) (a b : Color) :
    Sieve.hit (endsAt i j a b) Fits d ↔ d i = a ∧ d j = b := by
  constructor
  · rintro ⟨T,m,h⟩
    obtain rfl := List.mem_singleton.mp m
    exact ⟨(h i).1 rfl,(h j).2 rfl⟩
  · rintro ⟨hi,hj⟩
    exact ⟨_,List.mem_singleton_self _,fun u =>
      ⟨fun eq => (congrArg d eq).trans hi,fun eq => (congrArg d eq).trans hj⟩⟩

noncomputable def touches (E : V → V → Prop) (l : List V) (a b g : Color) (p r : V) :=
  l.flatMap fun i => (Sieve.restrictTo l (Adj E i)).flatMap fun j =>
    both (roads E l a b p i) (both (roads E l a g r j) (endsAt i j b g))

theorem touches_iff (hs : EdgeTable E l) (a b g : Color) (p r : V) :
    Sieve.hit (touches E l a b g p r) Fits d ↔
      Kempe.Contact E d b g (Link E d a b p) (Link E d a g r) := by
  simp only [touches,some_iff,Clauses.mem_restrict,meet_iff,ends_iff,roads_iff hs]
  constructor
  · rintro ⟨i,_,j,⟨_,e⟩,u,w,hi,hj⟩
    exact ⟨i,j,u,hi,w,hj,e⟩
  · rintro ⟨i,j,u,hi,w,hj,e⟩
    exact ⟨i,(adj_mem hs e).1,j,⟨(adj_mem hs e).2,e⟩,u,w,hi,hj⟩

open Xinghan.Shadow (Seat)
open Xinghan.Shadow.Seat

def Jam (E : V → V → Prop) (x : Seat → V) (b d : V → Color) :=
  Link E d (b (x q)) (b (x s)) (x q) (x s) ∧
  Link E d (b (x q)) (b (x t)) (x q) (x t) ∧
  Kempe.Contact E d (b (x s)) (b (x t)) (Link E d (b (x p)) (b (x s)) (x p))
    (Link E d (b (x p)) (b (x t)) (x r))

noncomputable def tests (E : V → V → Prop) (l : List V) (x : Seat → V) (b : V → Color) :=
  both (roads E l (b (x q)) (b (x s)) (x q) (x s))
    (both (roads E l (b (x q)) (b (x t)) (x q) (x t))
      (touches E l (b (x p)) (b (x s)) (b (x t)) (x p) (x r)))

theorem jam_iff (hs : EdgeTable E l) (x : Seat → V) (b : V → Color) :
    Sieve.hit (tests E l x b) Fits d ↔ Jam E x b d := by
  simp only [tests,meet_iff,touches_iff hs,roads_iff hs,Jam]

end Xinghan.BitFiber
