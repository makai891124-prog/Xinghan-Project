import FifteenWideStep

/-!
两行和三行消元可以和任意多个相关行消元交错。最终只需判别一个二元系统。
-/
namespace Xinghan.Marked.Wide

open Q Pivot

variable {S : Type} [DecidableEq S]
variable {x y : S} {l k s t : List S} {ls gs : List (List S)} {d : S → Nat}

inductive Move (S : Type) where
  | small (i : S)
  | wide (p : Layout S)

def disk : Move S → S
  | .small i => i
  | .wide p => p.x

def chain (le : S → S → Bool) (s : List S) :
    List (Move S) → List (List S) → Option (List (List S))
  | [], ls => some ls
  | .small i::ms, ls =>
    match reduce [i] ls with
    | none => none
    | some r => chain le s ms r
  | .wide p::ms, ls =>
    if admissible le (ms.map disk) s ls p then chain le s ms p.after else none

variable {le : S → S → Bool} {ms : List (Move S)}

theorem chain_exact (n : (ms.map disk++s).Nodup) (c : Clean ls)
    (u : used (ms.map disk++s) ls) (j : chain le s ms ls = some gs) :
    Exact (ms.map disk) s ls gs := by
  induction ms generalizing ls with
  | nil =>
    obtain rfl := Option.some.inj j
    exact ⟨n,u,u,c,by simp,fun _ _ _ _ => rfl⟩
  | cons i ms ih =>
    rw [List.map_cons,List.cons_append] at n u
    cases i with
    | small i =>
      rw [chain] at j
      cases z : reduce [i] ls with
      | none => rw [z] at j; contradiction
      | some r =>
        rw [z] at j
        obtain ⟨cr,ur,_⟩ := reduced (s := ms.map disk ++ s) c u z
        exact extend (t := [i]) n c u z (ih (List.nodup_cons.mp n).2 cr ur j)
    | wide p =>
      rw [chain] at j
      split at j
      next k =>
        obtain ⟨cr,ur⟩ := step_output k
        exact step_exact n u k (ih (List.nodup_cons.mp n).2 cr ur j)
      contradiction

theorem chain_rank (n : (ms.map disk++s).Nodup) (c : Clean ls)
    (u : used (ms.map disk++s) ls) (j : chain le s ms ls = some gs) :
    (∃ d, Available (ms.map disk) s ls d) ↔ Onto gs := (chain_exact n c u j).rank

theorem chain_coefficient (n : (ms.map disk++s).Nodup) (c : Clean ls)
    (u : used (ms.map disk++s) ls) (j : chain le s ms ls = some gs)
    (z : ∀ i ∈ ms.map disk, d i = 0) (o : ∀ i ∈ s, 0 < d i)
    (e : degreeZero (ms.map disk++s) ls d) :
    coefficient (ms.map disk++s) ls d = coefficient s gs d := by
  have k := chain_exact n c u j
  rw [← closed_coefficient _ n ls u d e,
    ← closed_coefficient _ k.out gs k.cols d ((k.degree z).mp e)]
  exact k.value _ z o e

end Xinghan.Marked.Wide
