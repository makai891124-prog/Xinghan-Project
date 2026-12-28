import FifteenJetOptimal

/-!
不预设合法着色。一个非零条件和中至少有一个非零的下一层条件和。按坐标递归挑选，最后乘积非零保证每一个因子都非零。
-/
namespace Xinghan.Marked.Contact.Span.Reach.Tangent
open Q
variable {n : Nat}

open EndFilm

def selectQ (f : Q → Q) : Q :=
  if f 0≠0 then 0 else if f 1≠0 then 1 else if f b≠0 then b else c

theorem select_good {f} (h : fieldSum f≠0) : f (selectQ f)≠0 := by
  unfold selectQ
  split
  · assumption
  split
  · assumption
  split
  · assumption
  rename_i x y z
  intro p
  apply h
  simp only [ne_eq,Decidable.not_not] at x y z
  change f 0 + f 1 + (f b + f c)=0
  simp only [x,y,z,p,add0]

def pick2 (f : F2) : RootL :=
  let x := selectQ (fun x => fieldSum (f x))
  (x,selectQ (f x))

def pick4 (f : F4) : RootR :=
  let a := pick2 (fun u v => fieldSum fun z => fieldSum (f u v z))
  (a.1,a.2,pick2 (f a.1 a.2))

theorem good2 {f : F2} (p : fieldSum (fun x => fieldSum (f x))≠0) :
    f (pick2 f).1 (pick2 f).2≠0 :=
  select_good (select_good p)

theorem good4 {f : F4} (p : fieldSum (fun u => fieldSum fun v =>
    fieldSum fun z => fieldSum (f u v z))≠0) :
    f (pick4 f).1 (pick4 f).2.1 (pick4 f).2.2.1 (pick4 f).2.2.2 ≠ 0 :=
  good2 (f:=f (pick4 f).1 (pick4 f).2.1)
    (good2 (f:=fun u v => fieldSum fun z => fieldSum (f u v z)) p)

theorem product_ok {s : List Q} (p : product s≠0) : compatible s := by
  induction s with
  | nil => simp [compatible]
  | cons y s ih =>
    have e : y≠0 := by intro h;apply p;rw [product,h,zero_mul]
    have f : product s≠0 := by intro h;apply p;rw [product,h,mul0]
    simp only [compatible,List.mem_cons,not_or]
    exact ⟨Ne.symm e,ih f⟩

def leftInput (k : EndFilm) (x y : Q) := wl k x y * atLeft k x y 18
def rightInput (u v z r : Q) := wr u v z r * atRight u v z r 22

def chooseL (k : EndFilm) := pick2 (leftInput k)
def chooseR := pick4 rightInput

theorem chooseL_good (k : EndFilm) :
    compatible (lf k (chooseL k).1 (chooseL k).2) := by
  have p : (lval k 18).1≠0 := by rw [(opening k).1];cases k <;> decide
  have a := good2 (f:=leftInput k) p
  apply product_ok;intro h;apply a
  change product (lf k (chooseL k).1 (chooseL k).2) * _=0
  rw [h,zero_mul]

theorem chooseR_good :
    compatible (rf chooseR.1 chooseR.2.1 chooseR.2.2.1 chooseR.2.2.2) := by
  have p : (rval 22).1≠0 := by rw [closing];decide
  have a := good4 (f:=rightInput) p
  apply product_ok;intro h;apply a
  change product (rf chooseR.1 chooseR.2.1 chooseR.2.2.1 chooseR.2.2.2) * _=0
  rw [h,zero_mul]

end Xinghan.Marked.Contact.Span.Reach.Tangent
