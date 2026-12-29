import FifteenWideChain

/-!
从一条具体路径补全点表。外层 none 是未通过路径检查，内层 none 才是否定同一留空集合。
-/
namespace Xinghan.Marked.Wide

open Q Pivot

variable {S : Type} [DecidableEq S]
variable {x y : S} {l k s t : List S} {ls gs : List (List S)} {d : S → Nat}
variable {le : S → S → Bool} {ms : List (Move S)}

def contract (le : S → S → Bool) (s : List S) (ms : List (Move S)) (ls : List (List S)) :=
  if decide (ms.map disk++s).Nodup && checkRows (ms.map disk++s) ls
  then chain le s ms ls else none

theorem contract_exact (m : contract le s ms ls = some gs) : Exact (ms.map disk) s ls gs := by
  rw [contract] at m
  split at m
  next j =>
    simp only [Bool.and_eq_true,decide_eq_true_eq,checkRows_iff] at j
    exact chain_exact j.1 j.2.1 j.2.2 m
  contradiction

def decideDots (le : S → S → Bool) (s : List S) (ms : List (Move S)) (ls : List (List S)) :
    Option (Option (S → Nat)) :=
  match contract le s ms ls with
  | none => none
  | some r => if binary (fill s r) s r = 1 then some (some (fill s r)) else some none

theorem decide_out : decideDots le s ms ls = none ↔ contract le s ms ls = none := by
  rw [decideDots]
  cases contract le s ms ls with
  | none => simp
  | some r => by_cases b : binary (fill s r) s r = 1 <;> simp [b]

theorem decide_no : decideDots le s ms ls = some none ↔
    (contract le s ms ls).isSome ∧ ¬∃ d, Available (ms.map disk) s ls d := by
  rw [decideDots]
  cases k : contract le s ms ls with
  | none => simp
  | some r =>
    rw [← (contract_exact k).decide_exists]
    simp

theorem decide_yes : (∃ d, decideDots le s ms ls = some (some d)) ↔
    (contract le s ms ls).isSome ∧ ∃ d, Available (ms.map disk) s ls d := by
  rw [decideDots]
  cases k : contract le s ms ls with
  | none => simp
  | some r =>
    rw [← (contract_exact k).decide_exists]
    by_cases b : binary (fill s r) s r = 1 <;> simp [b]

theorem decide_sound (m : decideDots le s ms ls = some (some d)) :
    Available (ms.map disk) s ls d := by
  rw [decideDots] at m
  cases k : contract le s ms ls with
  | none => rw [k] at m; contradiction
  | some r =>
    rw [k] at m
    change (if binary (fill s r) s r = 1 then some (some (fill s r)) else some none) = _ at m
    split at m
    next j =>
      obtain rfl := Option.some.inj (Option.some.inj m)
      have p := contract_exact k
      exact p.done (p.rank.mp (p.decide_exists.mp j))
    simp at m


def checkDots (le : S → S → Bool) (s : List S) (ms : List (Move S)) (ls : List (List S))
    (d : S → Nat) :=
  (ms.map disk).all (fun i => decide (d i = 0)) &&
  s.all (fun i => decide (0 < d i ∧ d i ≤ 2)) &&
  decide (timesUsed (ms.map disk++s) d + ls.length = 2*(ms.map disk++s).length) &&
  match contract le s ms ls with
  | none => false
  | some r => decide (binary d s r = 1)

theorem check_iff : checkDots le s ms ls d = true ↔
    (contract le s ms ls).isSome ∧ Available (ms.map disk) s ls d := by
  simp only [checkDots,Bool.and_eq_true,List.all_eq_true,decide_eq_true_eq]
  cases k : contract le s ms ls with
  | none => simp
  | some r =>
    have a := contract_exact k
    simp only [Option.isSome_some,true_and,decide_eq_true_eq]
    constructor
    · rintro ⟨⟨⟨z,w⟩,g⟩,v⟩
      exact (a.success z w g).mpr v
    intro h
    exact ⟨⟨⟨h.1,h.2.1⟩,h.2.2.2.2.1⟩,(a.success h.1 h.2.1 h.2.2.2.2.1).mp h⟩

theorem cert {E : Type} {fs : List (Star E)} {label : E → List S}
    (k : fits fs label ls = true) (a : checkDots le s ms ls d = true) :
    LiveFilm (ms.map disk++s) ls d ∧ coefficient (ms.map disk++s) ls d = 1 ∧
    ∃ c, Proper fs c := by
  obtain ⟨n,u,e,v⟩ := (check_iff.mp a).2.2.2
  obtain ⟨_,j⟩ := nonzero_gates _ _ d (show doubled (ms.map disk++s) ls d ≠ 0 by
    rw [v]; exact one_nz)
  exact ⟨⟨n,u,e,v⟩,(closed_coefficient _ n _ u d e).symm.trans v,_,fits_proper k j⟩

end Xinghan.Marked.Wide
