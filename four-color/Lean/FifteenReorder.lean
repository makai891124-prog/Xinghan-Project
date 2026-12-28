import FifteenThreeBits

/-!
把后续横档和圆点一次写入新表，直接对全部新旧坐标求和，
与先沿新圆盘求和再在旧表上读数相等。因而前面的等价也用于整表。
-/

namespace Xinghan.Marked
open Q

variable {n r d : Nat} {w v : Points n → Q} {a : (Points n → Q) → Prop}

def newCup (w : Points n → Q) : Points (n+1) → Q
  | .cons t x => w x * t

def openCups (w : Points n → Q) : (r : Nat) → Points (n+r) → Q
  | 0 => w
  | r+1 => newCup (openCups w r)

theorem cup_reading (w : Points n → Q) (f : Points (n+1) → Q) :
    response (newCup w) f = response w (capRead f) := by
  unfold response
  rw [collectQ]
  simp only [capRead,fieldSum,newCup,massoc,splash,collect_add]

theorem direct_cups (w : Points n → Q) (r : Nat) (t : Points (n+r) → Q) :
    response (openCups w r) t = response w (closeCups n r t) := by
  induction r with
  | zero => rfl
  | succ r ih =>
    rw [openCups,closeCups,cup_reading]
    exact ih _

theorem dots_append (s t : List (Points n → Q)) (x : Points n) :
    readDots (s++t) x = readDots s x * readDots t x := by
  induction s with
  | nil => rw [List.nil_append,readDots,one_mul]
  | cons f s ih => rw [List.cons_append,readDots,readDots,ih,massoc]

def expandWeight (w : Points n → Q) (r : Nat) (s : List (Points (n+r) → Q)) :=
  tagged (openCups w r) (readDots s)

theorem direct_read (w : Points n → Q) (r : Nat) (s t : List (Points (n+r) → Q)) :
    response (expandWeight w r s) (readDots t) =
    response w (closeCups n r (readDots (s++t))) := by
  rw [← direct_cups]
  simp only [response,expandWeight,tagged,massoc,dots_append]

theorem same_expanded (h : Actual a) (p : sameDots w v a d) (s t : List (Points (n+r) → Q))
    (budget : s.length+t.length = d+2*r)
    (u : ∀ f ∈ s, Pay (n+r) 1 f) (y : ∀ f ∈ t, Pay (n+r) 1 f) :
    response (expandWeight w r s) (readDots t) =
      response (expandWeight v r s) (readDots t) := by
  rw [direct_read,direct_read]
  exact (all_future h).mpr p r s t budget u y

theorem transfer_expanded (s t : List (Points (1+r) → Q)) :
    response (expandWeight (tagged (cloudAt before16) (fun _ => 1)) r s) (readDots t) =
      response (expandWeight crossed26 r s) (readDots t) := by
  rw [funext sixteen_crossed]

end Xinghan.Marked
