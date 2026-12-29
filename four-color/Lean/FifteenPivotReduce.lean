import FifteenPivotFill
import FifteenTwigTree

/-!
只指定哪些盘留空。三次合并后输出一份二元行表，行数恰少两倍的留空盘数。
-/
namespace Xinghan.Marked.Pivot

open Q

variable {S : Type} [DecidableEq S]
variable {x y : S} {l k s t : List S} {ls gs : List (List S)} {d : S → Nat}

def reduce : List S → List (List S) → Option (List (List S))
  | [], ls => some ls
  | x::t, ls =>
    match (isolate x ls).1 with
    | [_,_] => reduce t (isolate x ls).2
    | [a,b,c] => reduce t (cancelSeeds (a++b++c)::(isolate x ls).2)
    | _ => none

theorem run_reduced (d : S → Nat) (s t : List S) (ls : List (List S)) :
    sweep d s t ls =
      (match reduce t ls with
       | none => 0
       | some r => binary d s r) := by
  induction t generalizing ls with
  | nil => rfl
  | cons x t ih =>
    rw [sweep,reduce]
    match (isolate x ls).1 with
    | [a,b] => exact ih _
    | [a,b,c] => exact ih _
    | [] | [_] | _::_::_::_::_ => rfl

theorem reduced (c : Clean ls) (u : used (t++s) ls) (a : reduce t ls = some gs) :
    Clean gs ∧ used s gs ∧ ls.length = 2*t.length + gs.length := by
  induction t generalizing ls with
  | nil =>
    obtain rfl := Option.some.inj a
    exact ⟨c,u,by simp⟩
  | cons x t ih =>
    obtain ⟨w,v⟩ := split_used (x := x) (s := t++s) c u
    have e := isolate_size x ls
    rw [reduce] at a
    match b : (isolate x ls).1 with
    | [i,j] =>
      rw [b] at e a
      obtain ⟨p,q,k⟩ := ih (split_clean c x).2 v a
      refine ⟨p,q,?_⟩
      simp only [List.length_cons,List.length_nil] at e ⊢
      omega
    | [i,j,k] =>
      rw [b] at e a w
      obtain ⟨p,q,l⟩ := ih (join_clean _ (split_clean c x).2) (join_used w v) a
      refine ⟨p,q,?_⟩
      simp only [List.length_cons,List.length_nil] at e l ⊢
      omega
    | [] | [_] | _::_::_::_::_ => rw [b] at a; contradiction

def Available (t s : List S) (ls : List (List S)) (d : S → Nat) :=
  (∀ i ∈ t, d i = 0) ∧ (∀ i ∈ s, 0 < d i ∧ d i ≤ 2) ∧
    LiveFilm (t++s) ls d

def Setup (t s : List S) (ls : List (List S)) :=
  (t++s).Nodup ∧ Clean ls ∧ used (t++s) ls ∧ Safe t ls

theorem necessary (h : Setup t s ls) (y : Available t s ls d) :
    ∃ r, reduce t ls = some r ∧ Onto r := by
  obtain ⟨n,c,u,b⟩ := h
  obtain ⟨z,p,_,_,e,a⟩ := y
  rw [sweep_dynamic n c u b z (fun i m => (p i m).1) (fun i m => (p i m).2) e,
    run_reduced] at a
  cases w : reduce t ls with
  | none => rw [w] at a; contradiction
  | some r =>
    rw [w] at a
    obtain ⟨m,j,_⟩ := reduced c u w
    have ns := (List.pairwise_append.mp n).2.1
    exact ⟨r,rfl,required s d ns j m (by change binary d s r = 1 at a; rw [a]; exact one_nz)⟩


theorem sufficient (h : Setup t s ls) (a : reduce t ls = some gs) (o : Onto gs) :
    Available t s ls (fill s gs) := by
  obtain ⟨n,c,u,k⟩ := h
  obtain ⟨m,j,b⟩ := reduced c u a
  have x := fill_correct (List.pairwise_append.mp n).2.1 m j o
  obtain ⟨e,v,p,f⟩ := x
  have z : ∀ i ∈ t, fill s gs i = 0 :=
    fun i w => f i (fun r => (List.pairwise_append.mp n).2.2 i w i r rfl)
  have g : degreeZero (t++s) ls (fill s gs) := by
    rw [degreeZero,Twig.dots_append,Twig.dots_zero z,List.length_append,b]
    rw [degreeZero] at e
    omega
  refine ⟨z,p,n,u,g,?_⟩
  rw [sweep_dynamic n c u k z (fun i w => (p i w).1) (fun i w => (p i w).2) g,
    run_reduced,a]
  exact v

theorem exact_rank (h : Setup t s ls) :
    (∃ f, Available t s ls f) ↔ ∃ r, reduce t ls = some r ∧ Onto r := by
  constructor
  · rintro ⟨_,e⟩
    exact necessary h e
  rintro ⟨r,a,o⟩
  exact ⟨_,sufficient h a o⟩

def choose (t s : List S) (ls : List (List S)) : Option (S → Nat) :=
  match reduce t ls with
  | none => none
  | some r => if binary (fill s r) s r = 1 then some (fill s r) else none

theorem choose_sound (h : Setup t s ls) (a : choose t s ls = some d) :
    Available t s ls d := by
  rw [choose] at a
  cases v : reduce t ls with
  | none => rw [v] at a; contradiction
  | some r =>
    rw [v] at a
    change (if binary (fill s r) s r = 1 then some (fill s r) else none) = _ at a
    split at a
    next k =>
      obtain rfl := Option.some.inj a
      obtain ⟨n,c,u,ready⟩ := h
      obtain ⟨p,j,_⟩ := reduced c u v
      have o := required s _ (List.pairwise_append.mp n).2.1 j p
        (show binary (fill s r) s r ≠ 0 by rw [k]; exact one_nz)
      exact sufficient ⟨n,c,u,ready⟩ v o
    contradiction

theorem choose_complete (h : Setup t s ls) (a : Available t s ls d) :
    ∃ e, choose t s ls = some e := by
  obtain ⟨r,v,o⟩ := necessary h a
  obtain ⟨n,c,u,_⟩ := h
  obtain ⟨p,j,_⟩ := reduced c u v
  have g := fill_correct (List.pairwise_append.mp n).2.1 p j o
  refine ⟨fill s r,?_⟩
  simp [choose,v,g.2.1]

theorem choose_iff (h : Setup t s ls) :
    (∃ d, choose t s ls = some d) ↔ ∃ d, Available t s ls d :=
  ⟨fun ⟨d,k⟩ => ⟨d,choose_sound h k⟩,fun ⟨_,k⟩ => choose_complete h k⟩

end Xinghan.Marked.Pivot
