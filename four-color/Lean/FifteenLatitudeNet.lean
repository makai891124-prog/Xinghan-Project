import FifteenLatitudeRecord

/-!
两极与 k 圈的球面三角图。使用有向边界和反向的并，边的种类与 spheres.belts 一致。不用分情况列举地图，自然数 n 和 k 都是参数。
-/
namespace Xinghan.Marked.Latitude

open Xinghan.Reduction Xinghan.Joint
open Xinghan.Boundary (Color)
open Xinghan.Ten (Face)

variable {n k : Nat} {i j x y : Fin n} {r t : Fin k} {w : Color} {c : Nat → Fin n}

inductive Site (n k : Nat)
  | north
  | ring (r : Fin k) (i : Fin n)
  | south
  deriving DecidableEq

open Xinghan.Marked.Latitude.Site

inductive Border : Site n k → Site n k → Prop
  | top {r : Fin k} (h : r.val=0) (i : Fin n) : Border .north (.ring r i)
  | bottom {r : Fin k} (h : r.val+1=k) (i : Fin n) : Border .south (.ring r i)
  | rim (r : Fin k) (i : Fin n) : Border (.ring r i) (.ring r (successor i))
  | across {r t : Fin k} (h : r.val+1=t.val) {i j : Fin n} (e : slope i j) :
      Border (.ring r i) (.ring t j)

theorem neq (h : 2≤n) {a b : Site n k} (e : Border a b) : a≠b := by
  cases e with
  | top => intro z; cases z
  | bottom => intro z; cases z
  | rim r i => simpa only [ne_eq,Site.ring.injEq,true_and] using Ne.symm (moves h i)
  | @across r t e i j s =>
    intro u
    have m := (Site.ring.inj u).1
    subst r
    omega

def net (h : 2≤n) (k : Nat) : Graph (Site n k) where
  edge a b := Border a b ∨ Border b a
  symm e := e.symm
  irr _ e := (neq h (e.elim id id)) rfl

def allSites (n k : Nat) : List (Site n k) :=
  dedup (.north :: .south :: (List.finRange k).flatMap fun r => (List.finRange n).map (ring r))

theorem present (a : Site n k) : a ∈ allSites n k := by
  rw [allSites,mem_dedup]
  cases a with
  | north => simp
  | south => simp
  | ring r i =>
    exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_flatMap.mpr
      ⟨r,List.mem_finRange _,List.mem_map.mpr ⟨i,List.mem_finRange _,rfl⟩⟩))

theorem covers (h : 2≤n) (k : Nat) : Supports (net h k) (allSites n k) :=
  ⟨dedup_nodup _,fun _ _ _ => ⟨present _,present _⟩⟩

def initial : Site n k → Bool
  | .north => true
  | .south => odd k
  | .ring r _ => odd r.val

def changed (c : Nat → Fin n) : Site n k → Bool
  | .north => true
  | .south => odd k
  | .ring r i => base r.val (c r.val) i

def Path (c : Nat → Fin n) (k : Nat) :=
  ∀ l, l+1<k → slope (c l) (c (l+1))

end Xinghan.Marked.Latitude
