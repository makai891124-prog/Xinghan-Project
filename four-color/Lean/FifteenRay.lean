import FifteenStack

/-!
只问一条线性式是否因这簇平移而变化。
命中三行时全和为一，命中四行时全和为四行余式之和。
-/

namespace Xinghan.Marked
open Q

variable {S : Type}

def shiftedLines (t : Q) : List (List S) → (S → Q) → Q
  | [], _ => 1
  | a::l,p => (t+lineQ a p)*shiftedLines t l p

theorem line_app (a b : List S) (p : S → Q) :
    lineQ (a++b) p = lineQ a p + lineQ b p := by
  induction a with
  | nil => simp [lineQ]
  | cons i a ih => rw [List.cons_append,lineQ,lineQ,ih,assocQ]

theorem ray_three (a b c : Q) :
    fieldSum (fun t => (t+a)*((t+b)*(t+c))) = 1 := by
  rcases a with _|(_|_|_) <;> rcases b with _|(_|_|_) <;>
    rcases c with _|(_|_|_) <;> rfl

theorem ray_four (a b c d : Q) :
    fieldSum (fun t => (t+a)*((t+b)*((t+c)*(t+d)))) = a+b+c+d := by
  rcases a with _|(_|_|_) <;> rcases b with _|(_|_|_) <;>
    rcases c with _|(_|_|_) <;> rcases d with _|(_|_|_) <;> rfl

variable [DecidableEq S]

def struck (v : List S) : List S → Bool
  | [] => false
  | i::a => xor (decide (i ∈ v)) (struck v a)

def projectAway (x : S) (a : List S) := a.filter fun i => decide (i ≠ x)

theorem ray_line (x : S) (v a : List S) (t : Q) (p : S → Q) :
    lineQ a (ray x v t p) =
    (if struck (x::v) a then t else 0) + lineQ (projectAway x a) p := by
  induction a with
  | nil => rfl
  | cons i a ih =>
    rw [lineQ,ih,struck,ray,plusQ (qset x 0 p i),swapAdd]
    congr 1
    · by_cases h : i ∈ x::v <;> cases e : struck (x::v) a <;> simp [h]
    · by_cases e : i = x <;> simp [projectAway,qset,e,lineQ]

def classifyRay (x : S) (v : List S) : List (List S) → List (List S) × List (List S)
  | [] => ([],[])
  | a::l =>
    let z := classifyRay x v l
    if struck (x::v) a then (projectAway x a::z.1,z.2) else (z.1,projectAway x a::z.2)

theorem split_ray (x : S) (v : List S) (ls : List (List S)) (p : S → Q) (t : Q) :
    productQ ls (ray x v t p) = productQ (classifyRay x v ls).2 p *
    shiftedLines t (classifyRay x v ls).1 p := by
  induction ls with
  | nil => rfl
  | cons a ls ih =>
    rw [productQ,ray_line,ih]
    simp only [classifyRay]
    split
    · rw [shiftedLines,← massoc,prodQ _ (productQ _ _),massoc]
    · rw [zero_add,productQ,massoc]

theorem classify_length (x : S) (v : List S) (ls : List (List S)) :
    (classifyRay x v ls).1.length + (classifyRay x v ls).2.length = ls.length := by
  induction ls with
  | nil => rfl
  | cons a ls ih =>
    simp only [classifyRay]
    split <;> simp only [List.length_cons] <;> omega

end Xinghan.Marked
