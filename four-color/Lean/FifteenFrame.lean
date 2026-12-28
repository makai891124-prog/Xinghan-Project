import FifteenRay

/-!
一张表，许多观测方向。证书的每一步给一个圆盘及随之改变的其他圆盘。
消去方向不要求来自原始坐标轴。每步严格少三个线性因子。
-/

namespace Xinghan.Marked
open Q

variable {S : Type}

def collapseRows (rest : List (List S)) : List (List S) → Option (List (List S))
  | [_,_,_] => some rest
  | [a,b,c,d] => some ((a++b++c++d)::rest)
  | _ => none

theorem collapse_sum {r l u : List (List S)}
    (h : collapseRows r l = some u) :
    l.length + r.length = u.length + 3 ∧ ∀ p,
    fieldSum (fun t => productQ r p * shiftedLines t l p) = productQ u p := by
  match l with
  | [a,b,c] =>
    simp only [collapseRows,Option.some.injEq] at h
    subst u
    refine ⟨by simp [Nat.add_comm],fun p => ?_⟩
    rw [field_scale]
    simp only [shiftedLines,mul1,ray_three]
  | [a,b,c,d] =>
    simp only [collapseRows,Option.some.injEq] at h
    subst u
    refine ⟨by simp; omega,fun p => ?_⟩
    rw [field_scale,productQ,prodQ]
    simp only [shiftedLines,mul1,ray_four,line_app]
  | [] | [_] | [_,_] | _::_::_::_::_::_ => simp [collapseRows] at h

variable [DecidableEq S]

def turnFrame (x : S) (v : List S) (ls : List (List S)) :=
  collapseRows (classifyRay x v ls).2 (classifyRay x v ls).1

theorem frame_drop {x : S} {v s : List S} (hv : ∀ y ∈ v, y ∈ s)
    {ls u : List (List S)} (a : turnFrame x v ls = some u) :
    ls.length = u.length+3 ∧ totalQ (x::s) (productQ ls) = totalQ s (productQ u) := by
  obtain ⟨size,eq⟩ := collapse_sum a
  rw [classify_length] at size
  refine ⟨size,?_⟩
  rw [total_ray x v s hv]
  congr 1
  funext p
  simp only [split_ray]
  exact eq p

def directions : List S → List (List S) → List (List S) → Bool
  | [], [], ls => ls.isEmpty
  | x::s, v::vs, ls =>
    v.all (fun y => decide (y ∈ s)) &&
    match turnFrame x v ls with
    | none => false
    | some u => directions s vs u
  | _, _, _ => false

theorem directions_sound (s : List S) {vs ls : List (List S)}
    (a : directions s vs ls = true) :
    ls.length = 3*s.length ∧ totalQ s (productQ ls) = 1 := by
  induction s generalizing vs ls with
  | nil =>
    cases vs with
    | nil =>
      cases ls with
      | nil => exact ⟨rfl,rfl⟩
      | cons _ _ => cases a
    | cons _ _ => cases a
  | cons x s ih =>
    cases vs with
    | nil => cases a
    | cons v vs =>
      rw [directions,Bool.and_eq_true] at a
      have h : ∀ y ∈ v, y ∈ s :=
        fun y z => of_decide_eq_true (List.all_eq_true.mp a.1 y z)
      cases e : turnFrame x v ls with
      | none => simp [e] at a
      | some u =>
        obtain ⟨len,m⟩ := frame_drop h e
        obtain ⟨len',z⟩ := ih (vs:=vs) (ls:=u) (by simpa only [e] using a.2)
        rw [List.length_cons,len,len',m,z]
        exact ⟨by omega,rfl⟩

omit [DecidableEq S] in
theorem bundle_size (s : List S) (d : S → Nat) (ls : List (List S)) :
    (bundle s d ls).length = timesUsed s d + s.length + ls.length := by
  induction s with
  | nil => simp [bundle,timesUsed]
  | cons x s ih => rw [bundle,List.length_append,List.length_replicate,ih,timesUsed,List.length_cons]; omega

theorem mixed_sound {s : List S} (hs : s.Nodup) {d : S → Nat} {vs ls : List (List S)}
    (a : directions s vs (bundle s d ls) = true) :
    degreeZero s ls d ∧ doubled s ls d = 1 := by
  obtain ⟨size,e⟩ := directions_sound s a
  rw [bundle_size] at size
  rw [total_doubled _ hs] at e
  exact ⟨by unfold degreeZero; omega,e⟩

theorem mixed_certificate {s : List S} (hs : s.Nodup) {d : S → Nat} {vs ls : List (List S)}
    {E : Type} {fs : List (Star E)} {label : E → List S} (k : fits fs label ls = true)
    (a : directions s vs (bundle s d ls) = true) :
    degreeZero s ls d ∧ doubled s ls d = 1 ∧ ∃ c, Proper fs c := by
  obtain ⟨g,t⟩ := mixed_sound hs a
  obtain ⟨c,e⟩ := nonzero_gates s ls d (by rw [t]; exact one_nz)
  exact ⟨g,t,_,fits_proper k e⟩

end Xinghan.Marked
