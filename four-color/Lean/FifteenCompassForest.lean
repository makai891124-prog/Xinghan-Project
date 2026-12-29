import FifteenCompassPath

/-!
用可达集合选定共同参照点。这里允许任意类型，使用经典选择。有限输入可由生成森林求解。
-/
namespace Xinghan.Marked.Compass

open Exchange DASMobius DASFoundations

variable {S : Type} {s : List S} {r a b c i j : S} {n : Nat}
variable {w v g : S → S → Bool} {f d : S → Bool}
variable {A : S → S → Prop} {x y : Bool}

theorem reach_id (g : BothWays A) (e : A a b) :
    Reach A w a = Reach A w b := by
  funext i
  apply propext
  constructor
  · rintro ⟨x,p⟩
    exact ⟨_,(across (g _ _ e) w).thenGo p⟩
  rintro ⟨x,p⟩
  exact ⟨_,(across e w).thenGo p⟩

theorem root_exists (w : S → S → Bool) (A : S → S → Prop) (a : S) :
    ∃ b, Reach A w a b := ⟨a,false,.stay _⟩

noncomputable def representative (A : S → S → Prop) (w : S → S → Bool) (a : S) :=
  Classical.choose (root_exists w A a)

noncomputable def reading (A : S → S → Prop) (w : S → S → Bool) (a : S) :=
  Classical.choose (show Reach A w a (representative A w a) from
    Classical.choose_spec (root_exists w A a))

theorem reading_route (A : S → S → Prop) (w : S → S → Bool) (a : S) :
    Route A w a (representative A w a) (reading A w a) :=
  Classical.choose_spec (show Reach A w a (representative A w a) from
    Classical.choose_spec (root_exists w A a))

theorem coherent {P Q : S → Prop} (e : P=Q) (h : ∃ x, P x) (k : ∃ x, Q x) :
    Classical.choose h = Classical.choose k := by subst Q; rfl

theorem common_root (g : BothWays A) (e : A a b) :
    representative A w a = representative A w b :=
  coherent (reach_id g e) (root_exists w A a) (root_exists w A b)

theorem global_choice (g : BothWays A) (h : Alt w) (q : Stable A w) :
    Solves A w (reading A w) := by
  intro i j e
  have p := reading_route A w i
  rw [common_root g (w := w) e] at p
  have t := unique g h q p ((across e w).thenGo (reading_route A w j))
  rw [t,Bool.xor_assoc,Bool.xor_self,Bool.xor_false]

theorem feasible (g : BothWays A) (h : Alt w) :
    (∃ f, Solves A w f) ↔ Stable A w :=
  ⟨fun ⟨_,p⟩ => consistent p,fun q => ⟨_,global_choice g h q⟩⟩

end Xinghan.Marked.Compass
