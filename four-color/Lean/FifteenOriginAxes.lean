import FifteenOriginDouble

/-!
格上的每一步可以独立跳换整数原点、旋转坐标轴整倍直角。同一步的端点共用视角。方向已知可还原二倍有向面积，方向未知可用长平方回收它的奇偶。
-/
namespace Xinghan.Marked.Moving

open Compass

variable {S : Type} {n : Nat} {a : Nat → S} {u v : Nat → Int} {x y : S → Int}

abbrev Grid := Int × Int
inductive Angle
  | zero | right | half | left

def rotate : Angle → Grid → Grid
  | .zero, (a,b) => (a,b)
  | .right, (a,b) => (b,-a)
  | .half, (a,b) => (-a,-b)
  | .left, (a,b) => (-b,a)

def undo : Angle → Angle
  | .zero => .zero
  | .right => .left
  | .half => .half
  | .left => .right

def minus (r s : Grid) : Grid := (r.1-s.1,r.2-s.2)
def mag (r : Grid) := r.1*r.1 + r.2*r.2

structure Station where
  site : Grid
  view : Angle

def locate (s : Station) (p : Grid) := rotate s.view (minus p s.site)

def worldwide (r : Angle) (q p : Grid) := rotate (undo r) (minus p q)

theorem recover_step (s : Station) (p q : Grid) :
    worldwide s.view (locate s p) (locate s q) = minus q p := by
  rcases s with ⟨o,_|_|_|_⟩ <;> simp [worldwide,locate,rotate,minus,undo] <;> omega

theorem squared (r : Angle) (p : Grid) : mag (rotate r p) = mag p := by
  cases r <;> simp [mag,rotate,Int.add_comm,Int.neg_mul_neg]

theorem local_length (s : Station) (p q : Grid) :
    mag (minus (locate s q) (locate s p)) = mag (minus q p) := by
  rw [← squared (undo s.view)]
  exact congrArg mag (recover_step s p q)

def converted (a : Nat → S) (p : S → Grid) (t : Nat → Station) (i : Nat) :=
  worldwide (t i).view (locate (t i) (p (a i))) (locate (t i) (p (a (i+1))))

theorem arbitrary_tour (h : 0 < n) (p : Fin n → S) (r : S → Grid) (t : Nat → Station) :
    swept n (fun i => (converted (cyclic h p) r t i).1)
      (fun i => (converted (cyclic h p) r t i).2) =
    twiceArea h p (fun j => (r j).1) (fun j => (r j).2) := by
  simp only [converted,recover_step,minus]
  exact from_time h p (fun j => (r j).1) (fun j => (r j).2)

def length_log (h : 0 < n) (p : Fin n → S) (r : S → Grid)
    (t : Fin n → Station) (i : Fin n) :=
  mag (minus (locate (t i) (r (p (Compass.step h i)))) (locate (t i) (r (p i))))

theorem blind (h : 0 < n) (p : Fin n → S) (r : S → Grid) (t : Fin n → Station) :
    Accurate h p (fun j => (r j).1) (fun j => (r j).2) (length_log h p r t) := by
  intro i
  have d (a b : Int) : (a-b)*(a-b) = (b-a)*(b-a) := by
    rw [show a-b = -(b-a) by omega,Int.neg_mul_neg]
  rw [length_log,local_length,mag,lengthSq,minus]
  simp only [d _ (r (p i)).1,d _ (r (p i)).2]


theorem no_direction (h : 0 < n) (p : Fin n → S) (r : S → Grid) (t : Fin n → Station) :
    DASMobius.holonomy (byLength (length_log h p r t)) =
    spin (low (twiceArea h p (fun j => (r j).1) (fun j => (r j).2))) :=
  length_area h p _ _ (blind h p r t)

def localPair (h : 0 < n) (p : Fin n → Grid) (t : Fin n → Station) (i : Fin n) :=
  (locate (t i) (p i),locate (t i) (p (Compass.step h i)))

def parA : Fin 4 → Grid
  | 0 => (0,0)
  | 1 => (1,2)
  | 2 => (3,3)
  | 3 => (2,1)

def parB : Fin 4 → Grid
  | 0 => (0,0)
  | 1 => (1,2)
  | 2 => (2,0)
  | 3 => (1,-2)

def stationsA (i : Fin 4) : Station :=
  ⟨parA i,if i.val%2=1 then .right else .zero⟩

def stationsB (i : Fin 4) : Station := ⟨parB i,.zero⟩

theorem two_areas :
    (∀ i, localPair (by decide) parA stationsA i = localPair (by decide) parB stationsB i) ∧
    twiceArea (by decide) parA Prod.fst Prod.snd = -6 ∧
    twiceArea (by decide) parB Prod.fst Prod.snd = -8 := by decide

def naive (h : 0 < n) (p : Fin n → Grid) (t : Fin n → Station) :=
  plusInt n (fun i => let z := localPair h p t ⟨i%n,Nat.mod_lt _ h⟩
                      z.1.1*z.2.2 - z.2.1*z.1.2)

def unitTri : Fin 3 → Grid
  | 0 => (0,0)
  | 1 => (1,0)
  | 2 => (0,1)

theorem reset_loses :
    naive (by decide) unitTri (fun i => ⟨unitTri i,.zero⟩) = 0 ∧
    twiceArea (by decide) unitTri Prod.fst Prod.snd = 1 := by decide

end Xinghan.Marked.Moving
