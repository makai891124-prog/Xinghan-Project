import FifteenFrame

/-!
从最后一行向原图回走。每步只须在四个值中找到一个使乘积非零的值。
这里不借助全局搜索或给定的合法边着色。
-/

namespace Xinghan.Marked
open Q

def pickQ (g : Q → Q) : Q :=
  if g 0 ≠ 0 then 0 else if g 1 ≠ 0 then 1 else if g (.exp .a) ≠ 0 then .exp .a else .exp .b

theorem pickQ_ok (g : Q → Q) (h : fieldSum g ≠ 0) : g (pickQ g) ≠ 0 := by
  unfold pickQ
  split
  · assumption
  split
  · assumption
  split
  · assumption
  next t =>
    intro f
    apply h
    simp_all [fieldSum]

variable {S : Type} [DecidableEq S]

def rise : List S → List (List S) → List (List S) → (S → Q)
  | x::s, v::vs, ls =>
    match turnFrame x v ls with
    | none => fun _ => 0
    | some u =>
      let p := rise s vs u
      let g := fun t => productQ ls (ray x v t p)
      ray x v (pickQ g) p
  | _, _, _ => fun _ => 0

theorem rise_ok (s : List S) {vs ls : List (List S)} (a : directions s vs ls = true) :
    productQ ls (rise s vs ls) ≠ 0 := by
  induction s generalizing vs ls with
  | nil =>
    cases vs with
    | nil =>
      cases ls with
      | nil => exact one_nz
      | cons _ _ => cases a
    | cons _ _ => cases a
  | cons x s ih =>
    cases vs with
    | nil => cases a
    | cons v vs =>
      rw [directions,Bool.and_eq_true] at a
      cases e : turnFrame x v ls with
      | none => simp [e] at a
      | some u =>
        let p := rise s vs u
        have h : productQ u p ≠ 0 := ih (ls:=u) (vs:=vs) (by simpa only [e] using a.2)
        rw [rise,e]
        apply pickQ_ok (fun t => productQ ls (ray x v t p))
        simp only [split_ray]
        rw [(collapse_sum e).2]
        exact h

omit [DecidableEq S] in
theorem disks_nonzero {s : List S} {p : S → Q} {d : S → Nat}
    (h : disksQ s d p ≠ 0) : ∀ i ∈ s, p i ≠ 0 := by
  induction s with
  | nil => simp
  | cons x s ih =>
    intro i m
    rw [disksQ] at h
    rcases List.mem_cons.mp m with rfl|z
    · intro e
      apply h
      rw [copiesQ,e,zero_mul,zero_mul]
    exact ih (by intro e; apply h; rw [e,mul0]) i z

omit [DecidableEq S] in
theorem read_back {p : S → Q} {s : List S} {ls : List (List S)}
    (a : used s ls) (h : ∀ i ∈ s, p i ≠ 0) :
    gates ls (fun i => unpack (p i)) = productQ ls p := by
  induction ls with
  | nil => rfl
  | cons l ls ih =>
    rw [gates,productQ,ih (fun k m => a k (List.mem_cons_of_mem _ m))]
    have t (u : List S) (m : ∀ i ∈ u, i ∈ s) : wire u (fun i => unpack (p i)) = lineQ u p := by
      induction u with
      | nil => rfl
      | cons x u ih =>
        rw [wire,lineQ,exp_unpack (h x (m x List.mem_cons_self)),ih (fun i e => m i (List.mem_cons_of_mem _ e))]
    rw [t l (a l List.mem_cons_self)]

def recoverColor {E : Type} (label : E → List S) (s : List S) (d : S → Nat)
    (vs ls : List (List S)) (e : E) :=
  unpack (wire (label e) (fun i => unpack (rise s vs (bundle s d ls) i)))

theorem recover_ok {s : List S} {d : S → Nat} {vs ls : List (List S)}
    {E : Type} {fs : List (Star E)} {label : E → List S} (k : fits fs label ls = true)
    (w : used s ls) (a : directions s vs (bundle s d ls) = true) :
    Proper fs (recoverColor label s d vs ls) := by
  let p := rise s vs (bundle s d ls)
  have e : productQ (bundle s d ls) p ≠ 0 := rise_ok s a
  rw [product_bundle] at e
  have h : disksQ s d p ≠ 0 := by intro f; apply e; rw [f,zero_mul]
  have g : gates ls (fun i => unpack (p i)) ≠ 0 := by
    rw [read_back w (disks_nonzero h)]
    intro f
    apply e
    rw [f,mul0]
  exact fits_proper k g

end Xinghan.Marked
