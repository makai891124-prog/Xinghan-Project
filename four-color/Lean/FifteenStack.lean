import FifteenWhole

/-!
线性式的一份圆盘因子，外加 d 份真实圆点。
从三值非零求和切换到包含零的四值全和，逐坐标证明相等。
-/

namespace Xinghan.Marked
open Q

variable {S : Type}

def lineQ : List S → (S → Q) → Q
  | [], _ => 0
  | i::l, p => p i + lineQ l p

def productQ : List (List S) → (S → Q) → Q
  | [], _ => 1
  | l::ls, p => lineQ l p * productQ ls p

def copiesQ (x : Q) : Nat → Q
  | 0 => 1
  | n+1 => x * copiesQ x n

def disksQ : List S → (S → Nat) → (S → Q) → Q
  | [], _, _ => 1
  | x::s, d, p => copiesQ (p x) (d x + 1) * disksQ s d p

def bundle : List S → (S → Nat) → List (List S) → List (List S)
  | [], _, ls => ls
  | x::s, d, ls => List.replicate (d x+1) [x] ++ bundle s d ls

theorem copies_exp (i : P) (n : Nat) : copiesQ (.exp i) n = exp (i*cubeRoot n) := by
  induction n with
  | zero => rw [cubeRoot,timesz]; rfl
  | succ n ih => rw [copiesQ,ih,cubeRoot,distpr,timesa,addp _ i,exp_add]

theorem copies_sum (n : Nat) (g : Q → Q) :
    fieldSum (fun t => copiesQ t (n+1) * g t) =
    step (cubeRoot (n+1)) (g (.exp .z)) (g (.exp .a)) (g (.exp .b)) := by
  simp only [fieldSum, show (1:Q) = .exp .z from rfl, show copiesQ 0 (n+1) = 0 by rw [copiesQ,zero_mul],
    zero_mul,zero_add,copies_exp,ztimes,atimes,btimes,step,assocQ]
  rw [show exp .z = 1 from rfl,one_mul]

theorem product_copies (x : S) (p : S → Q) (n : Nat) (ls : List (List S)) :
    productQ (List.replicate n [x] ++ ls) p = copiesQ (p x) n * productQ ls p := by
  induction n with
  | zero => rw [copiesQ,one_mul]; rfl
  | succ n ih => rw [List.replicate_succ,List.cons_append,productQ,lineQ,lineQ,add0,ih,copiesQ,massoc]

theorem product_bundle (s : List S) (d : S → Nat) (ls : List (List S)) (p : S → Q) :
    productQ (bundle s d ls) p = disksQ s d p * productQ ls p := by
  induction s with
  | nil => rw [disksQ,one_mul]; rfl
  | cons x s ih => rw [bundle,product_copies,ih,disksQ,massoc]

theorem product_gates (ls : List (List S)) (c : S → P) :
    productQ ls (fun i => exp (c i)) = gates ls c := by
  have aux (l : List S) : lineQ l (fun i => exp (c i)) = wire l c := by
    induction l with
    | nil => rfl
    | cons x l ih => rw [lineQ,wire,ih]
  induction ls with
  | nil => rfl
  | cons l ls ih => rw [productQ,gates,aux,ih]

variable [DecidableEq S]

theorem disks_off {x : S} (s : List S) (h : x ∉ s) (d : S → Nat) (t : Q) (p : S → Q) :
    disksQ s d (qset x t p) = disksQ s d p := by
  induction s with
  | nil => rfl
  | cons i s ih =>
    simp only [List.mem_cons,not_or] at h
    rw [disksQ,disksQ,ih h.2,show qset x t p i = p i by simp [qset,Ne.symm h.1]]

theorem total_disks (s : List S) (hs : s.Nodup) (d : S → Nat) (f : (S → Q) → Q) :
    totalQ s (fun p => disksQ s d p * f p) =
    read s (fun c => f (fun i => exp (c i))) (cupShift d) := by
  induction s generalizing f with
  | nil => rw [totalQ,read,disksQ,one_mul]; rfl
  | cons x s ih =>
    obtain ⟨k,t⟩ := List.nodup_cons.mp hs
    have eq (a : Q) (p : S → Q) : disksQ (x::s) d (qset x a p) * f (qset x a p) =
        copiesQ a (d x + 1) * (disksQ s d p * f (qset x a p)) := by
      rw [disksQ,disks_off s k,show qset x a p x = a by simp [qset],massoc]
    have lift (p : S → P) (i : P) :
        qset x (exp i) (fun j => exp (p j)) = fun j => exp (put x i p j) := by
      funext j
      by_cases e : j = x <;> simp [e,qset,put]
    rw [totalQ,read]
    simp only [eq,total_constant,ih t]
    rw [copies_sum]
    simp only [lift,cupShift]

theorem total_doubled (s : List S) (hs : s.Nodup) (ls : List (List S)) (d : S → Nat) :
    totalQ s (productQ (bundle s d ls)) = doubled s ls d := by
  have e : productQ (bundle s d ls) = fun p => disksQ s d p * productQ ls p :=
    funext (product_bundle s d ls)
  rw [e,total_disks s hs,doubled]
  simp only [product_gates]

end Xinghan.Marked
