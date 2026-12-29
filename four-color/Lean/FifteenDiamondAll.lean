import FifteenDiamondChecksum

/-!
只约定图外的坐标取零。亮的点表与 n+1 个二进制选择和 5n+4 个三进制选择一一对应。
完整性和唯一性都在真实边名上核对。
-/
namespace Xinghan.Marked.Diamond

open Q Side

variable {i j k n r : Nat} {b c d : Edge → P} {t x y : P}

def Bright (n : Nat) (d : Edge → P) :=
  score (ring n) d = 1 ∧ onlyOn (names (ring n)) d

theorem visible (n i : Nat) (a : Side) :
    (i,a) ∈ names (ring n) ↔ i<n+1 :=
  (all_names n).mem_iff.trans (roster_mem i a _)

theorem real (w : Code n) : Bright n (encode w) := by
  refine ⟨valid w,?_⟩
  rintro ⟨i,s⟩ h
  rw [visible] at h
  have u : i≠0 := by omega
  simp [encode,put,u,partialMark,h]

theorem take_sign (p : t≠.z) : orientation (decide (t=.a)) = t := by
  cases t with
  | z => exact (p rfl).elim
  | a => rfl
  | b => rfl

theorem back_partial (h : Bright n d) (e : Edge) (m : e ≠ (0,port)) :
    encode (decode n d) e = d e := by
  rw [encode,put_off m]
  obtain ⟨i,s⟩ := e
  by_cases v : i<n+1
  · have u := ((criterion _ _).mp h.1).1 i v
    have eq : missing (turnSum i d) (d (i,B)) (d (i,C)) (d (i,D)) = d (i,A) := by
      rw [turn_eq,back]
    cases s with
    | port =>
      cases i with
      | zero => exact (m rfl).elim
      | succ k => simp [partialMark,v,decode]
    | _ => simp [partialMark,v,decode,take_sign u,eq]
  have z := h.2 (i,s) (fun a => v ((visible ..).mp a))
  simp [partialMark,v,z]

theorem complete (h : Bright n d) : encode (decode n d) = d := by
  have p := ((criterion _ _).mp h.1).2
  rw [mass_perm (all_names n),turns] at p
  have w := single_change (d:=encode (decode n d)) (c:=d) (e:=(0,port))
      (roster_nd (n+1)) ((roster_mem ..).mpr (Nat.zero_lt_succ _))
      (fun i _ h' => back_partial h i h')
  rw [p,checks,pz,pz] at w
  funext e
  by_cases m : e=(0,port)
  · subst e; exact w.symm
  exact back_partial h e m

theorem unique_code (n : Nat) (d : Edge → P) :
    Bright n d ↔ ∃ u : Code n, encode u = d ∧ ∀ v : Code n, encode v = d → v=u := by
  constructor
  · intro h
    exact ⟨decode n d,complete h,fun v e => by rw [← e,recover]⟩
  rintro ⟨u,rfl,_⟩
  exact real u

end Xinghan.Marked.Diamond
