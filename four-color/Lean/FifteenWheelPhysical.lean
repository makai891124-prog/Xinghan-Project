import FifteenWheelCollect

/-!
从实名棱柱边到求值。任意点表通过回返次数判断。只看上圈就有一种统一放法，并给出合法三色存在性。
-/
namespace Xinghan.Marked.Wheel

open Q
variable {α : Type} [DecidableEq α]
variable {x a : α} {s : List α}

def readAt (x a : α) (s : List α) (t b r : α → Nat) :=
  AtEdge.value tag (marks x a s t b r) (rim x a s) (x::s)

theorem physical (h : (x::s).Nodup) (t b r : α → Nat) :
    readAt x a s t b r=doubled (x::s) (allRows r x a s) (fun i => t i+b i) := by
  rw [readAt,AtEdge.value,←all_single h,doubled]
  refine congrArg (fun f => read (x::s) f (cupShift fun _ => 0)) ?_
  funext c
  rw [marks,List.map_append,on_rails,together,together,←tour_forms,←loaded_tour,
      ←on_bars,←massoc,prodQ (gates (forms _) c),massoc]

theorem complete (h : (x::s).Nodup) (e : (x::s).getLast?=some a)
    {t b r : α → Nat} (l : (marks x a s t b r).length=(x::s).length) :
    AtEdge.live (prism x a s) (marks x a s t b r) ∧
      (readAt x a s t b r=1 ↔ fixed (tape (x::s) (fun i => t i+b i) r)=1) := by
  rw [count_marks e] at l
  rw [physical h,return_iff h e l,fixed_count e]
  exact ⟨located _ _ _,Iff.rfl⟩

omit [DecidableEq α] in
theorem no_load (v : List α) : rungs (fun _ => 0) v=links v := by
  induction v with
  | nil => rfl
  | cons i v ih =>
    cases v with
    | nil => rfl
    | cons j v =>
      change [i,j]::rungs (fun _ => 0) (j::v)=_
      rw [ih];rfl

def onTop (x a : α) (s : List α) :=
  marks x a s (dots (x::s)) (fun _ => 0) (fun _ => 0)

theorem marked_prism (h : (x::s).Nodup) (e : (x::s).getLast?=some a)
    (k : 3≤(x::s).length) :
    AtEdge.live (prism x a s) (onTop x a s) ∧
    (onTop x a s).length=(x::s).length ∧
    AtEdge.value tag (onTop x a s) (rim x a s) (x::s)=1 ∧
    ∃ c, Proper (prism x a s) c := by
  obtain ⟨l,t⟩ := success h e (by omega)
  have q : allRows (fun _ => 0) x a s=rim x a s := by
    rw [allRows,no_load];rfl
  have f : AtEdge.value tag (onTop x a s) (rim x a s) (x::s)=1 := by
    change readAt _ _ _ _ _ _=1
    rw [physical h,q];exact t
  refine ⟨located _ _ _,?_,f,?_⟩
  · rw [onTop,count_marks e,AtEdge.none,Nat.add_zero]
    exact l
  obtain ⟨c,z⟩ := nonzero_gates _ _ _ (show doubled (x::s) (rim x a s) (dots (x::s))≠0 by
    rw [t];exact one_nz)
  exact ⟨_,fits_proper (check_prism ..) z⟩

theorem all_sizes (n : Nat) (b : 3≤n) :
    ∃ (x a : Nat) (s : List Nat),
    x::s=List.range n ∧ (x::s).getLast?=some a ∧
    (prism x a s).length=2*n ∧ AtEdge.live (prism x a s) (onTop x a s) ∧
    (onTop x a s).length=n ∧ AtEdge.value tag (onTop x a s) (rim x a s) (x::s)=1 ∧
    ∃ c, Proper (prism x a s) c := by
  cases p : List.range n with
  | nil => have l := List.range_ne_nil.mpr (show n≠0 by omega);contradiction
  | cons x s =>
    have h : (x::s).Nodup := p ▸ List.nodup_range
    have e := List.getLast?_eq_some_getLast (l:=x::s) (by simp)
    have l : (x::s).length=n := by rw [← p,List.length_range]
    obtain ⟨m,k,w⟩ := marked_prism h e (by omega)
    exact ⟨x,_,s,rfl,e,by rw [vertices,l],m,k.trans l,w⟩

end Xinghan.Marked.Wheel
