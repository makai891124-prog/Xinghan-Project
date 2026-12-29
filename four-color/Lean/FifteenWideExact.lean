import FifteenWideRelation

/-!
把原题变为一张全要放点的表，只要求在指定点数条件下保留读数。
-/
namespace Xinghan.Marked.Wide

open Q Pivot

variable {S : Type} [DecidableEq S]
variable {x y : S} {l k s t : List S} {ls gs : List (List S)} {d : S → Nat}

structure Exact (t s : List S) (ls gs : List (List S)) : Prop where
  unique : (t++s).Nodup
  input : used (t++s) ls
  cols : used s gs
  clean : Clean gs
  count : ls.length = gs.length + 2*t.length
  value : ∀ d : S → Nat, (∀ i ∈ t, d i = 0) → (∀ i ∈ s, 0 < d i) →
    degreeZero (t++s) ls d → doubled (t++s) ls d = doubled s gs d

theorem Exact.out (p : Exact t s ls gs) : s.Nodup := (List.pairwise_append.mp p.unique).2.1

theorem Exact.degree (p : Exact t s ls gs) (z : ∀ i ∈ t, d i = 0) :
    degreeZero (t++s) ls d ↔ degreeZero s gs d := by
  rw [degreeZero,degreeZero,Twig.dots_append,Twig.dots_zero z,p.count,List.length_append]
  omega

theorem Exact.success (p : Exact t s ls gs) (z : ∀ i ∈ t, d i = 0)
    (o : ∀ i ∈ s, 0 < d i ∧ d i ≤ 2) (e : degreeZero (t++s) ls d) :
    Available t s ls d ↔ binary d s gs = 1 := by
  have u := fun i m => (o i m).1
  have k := p.value d z u e
  rw [binary_correct p.out p.clean p.cols u (fun i m => (o i m).2) ((p.degree z).mp e)] at k
  exact ⟨fun j => k.symm.trans j.2.2.2.2.2,fun j =>
    ⟨z,o,p.unique,p.input,e,k.trans j⟩⟩

theorem Exact.done (p : Exact t s ls gs) (o : Onto gs) :
    Available t s ls (fill s gs) := by
  obtain ⟨e,k,j,f⟩ := fill_correct p.out p.clean p.cols o
  have z : ∀ i ∈ t, fill s gs i = 0 :=
    fun i w => f i (fun r => (List.pairwise_append.mp p.unique).2.2 i w i r rfl)
  exact (p.success z j ((p.degree z).mpr e)).mpr k

theorem Exact.rank (p : Exact t s ls gs) :
    (∃ f, Available t s ls f) ↔ Onto gs := by
  constructor
  · rintro ⟨f,ok⟩
    have k := (p.success ok.1 ok.2.1 ok.2.2.2.2.1).mp ok
    exact required s f p.out p.cols p.clean (by rw [k]; exact one_nz)
  exact fun h => ⟨_,p.done h⟩

theorem Exact.decide_exists (p : Exact t s ls gs) :
    binary (fill s gs) s gs = 1 ↔ ∃ f, Available t s ls f := by
  rw [p.rank]
  exact ⟨fun k => required s _ p.out p.cols p.clean (by rw [k]; exact one_nz),
    fun a => (fill_correct p.out p.clean p.cols a).2.1⟩

end Xinghan.Marked.Wide
