import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_3414_aux

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def stepWire (w : List Bool) (g : Gate) : List Bool :=
  w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]

def runGates (gs : List Gate) (init : List Bool) : List Bool :=
  gs.foldl stepWire init

lemma getD_append_lt {α : Type*} (l1 l2 : List α) (i : Nat) (d : α) (h : i < l1.length) :
    (l1 ++ l2).getD i d = l1.getD i d := by
  have h1 : i < (l1 ++ l2).length := by simp; omega
  rw [List.getD_eq_getElem _ _ h1, List.getD_eq_getElem _ _ h, List.getElem_append_left h]

lemma getD_append_ge {α : Type*} (l1 l2 : List α) (i : Nat) (d : α) (h : l1.length ≤ i) :
    (l1 ++ l2).getD i d = l2.getD (i - l1.length) d := by
  by_cases h2 : i < (l1 ++ l2).length
  · have h3 : i - l1.length < l2.length := by simp at h2; omega
    rw [List.getD_eq_getElem _ _ h2, List.getD_eq_getElem _ _ h3, List.getElem_append_right h]
  · have h3 : ¬ (i - l1.length < l2.length) := by simp at h2; omega
    rw [List.getD_eq_default _ _ (Nat.le_of_not_lt h2),
        List.getD_eq_default _ _ (Nat.le_of_not_lt h3)]

lemma wires_eq_runGates (C : Circuit) (x : List Bool) :
    C.wires x = runGates C.gates x := rfl

lemma runGates_nil (init : List Bool) :
    runGates [] init = init := rfl

lemma runGates_cons (g : Gate) (gs : List Gate) (init : List Bool) :
    runGates (g :: gs) init = runGates gs (stepWire init g) := rfl

lemma runGates_append (gs1 gs2 : List Gate) (init : List Bool) :
    runGates (gs1 ++ gs2) init = runGates gs2 (runGates gs1 init) := by
  simp [runGates, List.foldl_append]

lemma runGates_length (gs : List Gate) (init : List Bool) :
    (runGates gs init).length = init.length + gs.length := by
  induction gs generalizing init with
  | nil => simp [runGates]
  | cons g gs ih =>
    rw [runGates_cons, ih]
    simp [stepWire]
    omega

lemma runGates_getD_lt (gs : List Gate) (init : List Bool) (i : Nat) (hi : i < init.length) :
    (runGates gs init).getD i false = init.getD i false := by
  induction gs generalizing init with
  | nil => rfl
  | cons g gs ih =>
    have hi' : i < (stepWire init g).length := by simp [stepWire]; omega
    rw [runGates_cons, ih (stepWire init g) hi', stepWire, getD_append_lt _ _ _ _ hi]

lemma runGates_getD_gate (gs : List Gate) (init : List Bool) (j : Nat) (hj : j < gs.length) :
    (runGates gs init).getD (init.length + j) false =
      (gs[j]).op.eval ((gs[j]).inputs.map fun i => (runGates (gs.take j) init).getD i false) := by
  induction gs generalizing init j with
  | nil => cases hj
  | cons g gs ih =>
    cases j with
    | zero =>
      have hi : init.length < (stepWire init g).length := by simp [stepWire]
      rw [Nat.add_zero, runGates_cons, runGates_getD_lt gs (stepWire init g) init.length hi]
      rw [stepWire, getD_append_ge _ _ _ _ (le_refl _), Nat.sub_self]
      rfl
    | succ j' =>
      have hj' : j' < gs.length := Nat.lt_of_succ_lt_succ hj
      have heq : init.length + (j' + 1) = (stepWire init g).length + j' := by
        simp [stepWire]
        omega
      rw [runGates_cons, heq, ih (stepWire init g) j' hj']
      rfl

lemma take_getD (gs : List Gate) (init : List Bool) (k : ℕ) (hk : k ≤ gs.length) (w : ℕ) :
    (runGates (gs.take k) init).getD w false =
      if w < init.length + k then (runGates gs init).getD w false else false := by
  have hlen : (runGates (gs.take k) init).length = init.length + k := by
    rw [runGates_length, List.length_take, Nat.min_eq_left hk]
  split_ifs with h
  · have e : runGates gs init = runGates (gs.drop k) (runGates (gs.take k) init) := by
      rw [← runGates_append, List.take_append_drop]
    rw [e]
    exact (runGates_getD_lt (gs.drop k) (runGates (gs.take k) init) w (by omega)).symm
  · exact List.getD_eq_default _ _ (by omega)

lemma gate_final (gs : List Gate) (init : List Bool) (k : ℕ) (hk : k < gs.length) :
    (runGates gs init).getD (init.length + k) false =
      (gs[k]).op.eval ((gs[k]).inputs.map fun w =>
        if w < init.length + k then (runGates gs init).getD w false else false) := by
  rw [runGates_getD_gate gs init k hk]
  congr 1
  apply List.map_congr_left
  intro w _
  exact take_getD gs init k hk.le w

def newGate (g : Gate) (τ : ℕ → Bool ⊕ ℕ) : Gate :=
  match g.op with
  | GateOp.and =>
      if (∃ w ∈ g.inputs, τ w = Sum.inl false) then ⟨GateOp.or, []⟩
      else ⟨GateOp.and, g.inputs.filterMap fun w => (τ w).getRight?⟩
  | GateOp.or =>
      if (∃ w ∈ g.inputs, τ w = Sum.inl true) then ⟨GateOp.and, []⟩
      else ⟨GateOp.or, g.inputs.filterMap fun w => (τ w).getRight?⟩
  | _ =>
      match τ (g.inputs.headD 0) with
      | Sum.inl c => if c then ⟨GateOp.or, []⟩ else ⟨GateOp.and, []⟩
      | Sum.inr u => ⟨GateOp.not, [u]⟩

lemma all_filter (valD valC : ℕ → Bool) (τ : ℕ → Bool ⊕ ℕ) (l : List ℕ)
    (hc : ∀ w ∈ l, (∀ c, τ w = Sum.inl c → valC w = c) ∧ (∀ u, τ w = Sum.inr u → valD u = valC w))
    (hn : ¬ ∃ w ∈ l, τ w = Sum.inl false) :
    ((l.filterMap fun w => (τ w).getRight?).map valD).all id = (l.map valC).all id := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    have hc' : ∀ w ∈ l, (∀ c, τ w = Sum.inl c → valC w = c) ∧ (∀ u, τ w = Sum.inr u → valD u = valC w) :=
      fun w hw => hc w (List.mem_cons_of_mem _ hw)
    have hn' : ¬ ∃ w ∈ l, τ w = Sum.inl false := fun ⟨w, hw, e⟩ => hn ⟨w, List.mem_cons_of_mem _ hw, e⟩
    have ha := hc a (List.mem_cons_self)
    cases hτ : τ a with
    | inl c =>
      have hcv : valC a = c := ha.1 c hτ
      have hct : c = true := by
        cases c with
        | true => rfl
        | false => exact (hn ⟨a, List.mem_cons_self, hτ⟩).elim
      simp [hτ, hcv, hct, ih hc' hn']
    | inr u =>
      have hu : valD u = valC a := ha.2 u hτ
      simp [hτ, hu, ih hc' hn']

lemma any_filter (valD valC : ℕ → Bool) (τ : ℕ → Bool ⊕ ℕ) (l : List ℕ)
    (hc : ∀ w ∈ l, (∀ c, τ w = Sum.inl c → valC w = c) ∧ (∀ u, τ w = Sum.inr u → valD u = valC w))
    (hn : ¬ ∃ w ∈ l, τ w = Sum.inl true) :
    ((l.filterMap fun w => (τ w).getRight?).map valD).any id = (l.map valC).any id := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    have hc' : ∀ w ∈ l, (∀ c, τ w = Sum.inl c → valC w = c) ∧ (∀ u, τ w = Sum.inr u → valD u = valC w) :=
      fun w hw => hc w (List.mem_cons_of_mem _ hw)
    have hn' : ¬ ∃ w ∈ l, τ w = Sum.inl true := fun ⟨w, hw, e⟩ => hn ⟨w, List.mem_cons_of_mem _ hw, e⟩
    have ha := hc a (List.mem_cons_self)
    cases hτ : τ a with
    | inl c =>
      have hcv : valC a = c := ha.1 c hτ
      have hct : c = false := by
        cases c with
        | false => rfl
        | true => exact (hn ⟨a, List.mem_cons_self, hτ⟩).elim
      simp [hτ, hcv, hct, ih hc' hn']
    | inr u =>
      have hu : valD u = valC a := ha.2 u hτ
      simp [hτ, hu, ih hc' hn']

lemma newGate_eval (valD valC : ℕ → Bool) (τ : ℕ → Bool ⊕ ℕ) (g : Gate)
    (hop : g.op = GateOp.and ∨ g.op = GateOp.or ∨ g.op = GateOp.not)
    (hnot : g.op = GateOp.not → g.inputs.length = 1)
    (hc : ∀ w ∈ g.inputs, (∀ c, τ w = Sum.inl c → valC w = c) ∧ (∀ u, τ w = Sum.inr u → valD u = valC w)) :
    (newGate g τ).op.eval ((newGate g τ).inputs.map valD) = g.op.eval (g.inputs.map valC) := by
  obtain ⟨op, ins⟩ := g
  simp only at hop hnot hc
  rcases hop with rfl | rfl | rfl
  · by_cases h : ∃ w ∈ ins, τ w = Sum.inl false
    · obtain ⟨w, hw, e⟩ := h
      have hv : valC w = false := (hc w hw).1 false e
      have : (ins.map valC).all id = false := by
        rw [List.all_eq_false]
        exact ⟨valC w, List.mem_map.mpr ⟨w, hw, rfl⟩, by simp [hv]⟩
      simp [newGate, GateOp.eval, this, show (∃ w ∈ ins, τ w = Sum.inl false) from ⟨w, hw, e⟩]
    · simp only [newGate, h, ↓reduceIte, GateOp.eval]
      exact all_filter valD valC τ ins hc h
  · by_cases h : ∃ w ∈ ins, τ w = Sum.inl true
    · obtain ⟨w, hw, e⟩ := h
      have hv : valC w = true := (hc w hw).1 true e
      have : (ins.map valC).any id = true := by
        rw [List.any_eq_true]
        exact ⟨valC w, List.mem_map.mpr ⟨w, hw, rfl⟩, by simp [hv]⟩
      simp [newGate, GateOp.eval, this, show (∃ w ∈ ins, τ w = Sum.inl true) from ⟨w, hw, e⟩]
    · simp only [newGate, h, ↓reduceIte, GateOp.eval]
      exact any_filter valD valC τ ins hc h
  · have hl := hnot rfl
    obtain ⟨w, rfl⟩ := List.length_eq_one_iff.mp hl
    have hw := hc w (by simp)
    cases hτ : τ w with
    | inl c =>
      have hv : valC w = c := hw.1 c hτ
      cases c <;> simp [newGate, GateOp.eval, hτ, hv]
    | inr u =>
      have hv : valD u = valC w := hw.2 u hτ
      simp [newGate, GateOp.eval, hτ, hv]

lemma newGate_fan (τ : ℕ → Bool ⊕ ℕ) (g : Gate)
    (hop : g.op = GateOp.and ∨ g.op = GateOp.or ∨ g.op = GateOp.not)
    (hlen : g.inputs.length ≤ 2) :
    ((newGate g τ).op = GateOp.and ∨ (newGate g τ).op = GateOp.or ∨ (newGate g τ).op = GateOp.not) ∧
      (newGate g τ).inputs.length ≤ 2 := by
  obtain ⟨op, ins⟩ := g
  simp only at hop hlen
  have hf : (ins.filterMap fun w => (τ w).getRight?).length ≤ 2 :=
    (List.length_filterMap_le _ _).trans hlen
  rcases hop with rfl | rfl | rfl
  · by_cases h : ∃ w ∈ ins, τ w = Sum.inl false
    · simp [newGate, h]
    · simpa [newGate, h] using hf
  · by_cases h : ∃ w ∈ ins, τ w = Sum.inl true
    · simp [newGate, h]
    · simpa [newGate, h] using hf
  · cases hτ : τ (ins.headD 0) with
    | inl c =>
      have e : newGate ⟨GateOp.not, ins⟩ τ = if c then ⟨GateOp.or, []⟩ else ⟨GateOp.and, []⟩ := by
        simp only [newGate, hτ]
      rw [e]
      cases c <;> simp
    | inr u =>
      have e : newGate ⟨GateOp.not, ins⟩ τ = ⟨GateOp.not, [u]⟩ := by
        simp only [newGate, hτ]
      rw [e]
      simp

def F {n : ℕ} (gs : List Gate) (v : Fin n) (b : Bool) (x : Fin n → Bool) (w : ℕ) : Bool :=
  (runGates gs (List.ofFn (Function.update x v b))).getD w false

lemma F_input {n : ℕ} (gs : List Gate) (v : Fin n) (b : Bool) (x : Fin n → Bool) (w : ℕ) (hw : w < n) :
    F gs v b x w = Function.update x v b ⟨w, hw⟩ := by
  unfold F
  have hl : w < (List.ofFn (Function.update x v b)).length := by simpa using hw
  rw [runGates_getD_lt _ _ w hl, List.getD_eq_getElem _ _ hl]
  simp

lemma F_gate {n : ℕ} (gs : List Gate) (v : Fin n) (b : Bool) (x : Fin n → Bool) (k : ℕ)
    (hk : k < gs.length) :
    F gs v b x (n + k) = (gs[k]).op.eval ((gs[k]).inputs.map fun w =>
      if w < n + k then F gs v b x w else false) := by
  have h := gate_final gs (List.ofFn (Function.update x v b)) k hk
  simp only [List.length_ofFn] at h
  exact h

lemma input_ok {n : ℕ} (gs ds : List Gate) (v : Fin n) (b : Bool) (x : Fin n → Bool) (u : ℕ)
    (hu : u < n) (hv : u ≠ v.val) :
    (runGates ds (List.ofFn x)).getD u false = F gs v b x u := by
  have hl : u < (List.ofFn x).length := by simpa using hu
  rw [F_input gs v b x u hu, runGates_getD_lt _ _ u hl, List.getD_eq_getElem _ _ hl]
  have hne : (⟨u, hu⟩ : Fin n) ≠ v := fun e => hv (by rw [← e])
  simp [Function.update_of_ne hne]

structure Hyp {n : ℕ} (gs : List Gate) (v : Fin n) (b : Bool) (isK isP : ℕ → Prop) : Prop where
  fan : ∀ g ∈ gs, (g.op = GateOp.and ∨ g.op = GateOp.or ∨ g.op = GateOp.not) ∧ g.inputs.length ≤ 2
  nt : ∀ g ∈ gs, g.op = GateOp.not → g.inputs.length = 1
  disj : ∀ i, isK i → ¬ isP i
  hK : ∀ i (hi : i < gs.length), isK i →
    (∃ c : Bool, ∀ x, F gs v b x (n + i) = c) ∨
    (∃ w ∈ (gs[i]).inputs, ∃ c : Bool, ∀ x, F gs v b x w = c) ∨
    (∃ w ∈ (gs[i]).inputs, w < n + i ∧ ∀ x, F gs v b x (n + i) = F gs v b x w)
  hP : ∀ p, isP p → ∀ k (hk : k < gs.length), n + p ∈ (gs[k]).inputs →
    isP k ∨ (isK k ∧ ((∃ c : Bool, ∀ x, F gs v b x (n + k) = c) ∨
      ∃ w ∈ (gs[k]).inputs, w < n + k ∧ (∀ q, isP q → w ≠ n + q) ∧
        ∀ x, F gs v b x (n + k) = F gs v b x w))

lemma const_input {X : Type} (op : GateOp) (ins : List ℕ) (rd : X → ℕ → Bool)
    (hop : op = GateOp.and ∨ op = GateOp.or ∨ op = GateOp.not) (hlen : ins.length ≤ 2)
    (hnt : op = GateOp.not → ins.length = 1)
    (w0 : ℕ) (hw0 : w0 ∈ ins) (c0 : Bool) (hc : ∀ x, rd x w0 = c0) :
    (∃ c : Bool, ∀ x, op.eval (ins.map (rd x)) = c) ∨
      ∃ o ∈ ins, ∀ x, op.eval (ins.map (rd x)) = rd x o := by
  match ins, hlen, hnt, hw0 with
  | [], _, _, hw0 => simp at hw0
  | [a], _, _, hw0 =>
    have e : w0 = a := by simpa using hw0
    exact Or.inl ⟨op.eval [c0], fun x => by simp [← e, hc x]⟩
  | [a, d], _, hnt, hw0 =>
    have hw : w0 = a ∨ w0 = d := by simpa using hw0
    rcases hop with rfl | rfl | rfl
    · rcases hw with e | e
      · cases c0
        · exact Or.inl ⟨false, fun x => by simp [GateOp.eval, ← e, hc x]⟩
        · exact Or.inr ⟨d, by simp, fun x => by simp [GateOp.eval, ← e, hc x]⟩
      · cases c0
        · exact Or.inl ⟨false, fun x => by simp [GateOp.eval, ← e, hc x]⟩
        · exact Or.inr ⟨a, by simp, fun x => by simp [GateOp.eval, ← e, hc x]⟩
    · rcases hw with e | e
      · cases c0
        · exact Or.inr ⟨d, by simp, fun x => by simp [GateOp.eval, ← e, hc x]⟩
        · exact Or.inl ⟨true, fun x => by simp [GateOp.eval, ← e, hc x]⟩
      · cases c0
        · exact Or.inr ⟨a, by simp, fun x => by simp [GateOp.eval, ← e, hc x]⟩
        · exact Or.inl ⟨true, fun x => by simp [GateOp.eval, ← e, hc x]⟩
    · have := hnt rfl
      simp at this
  | _ :: _ :: _ :: _, hlen, _, _ => simp at hlen

lemma KA {n : ℕ} {gs : List Gate} {v : Fin n} {b : Bool} {isK isP : ℕ → Prop}
    (h : Hyp gs v b isK isP) (i : ℕ) (hi : i < gs.length) (hk : isK i) :
    (∃ c : Bool, ∀ x, F gs v b x (n + i) = c) ∨
      ∃ w, w < n + i ∧ (∀ q, isP q → w ≠ n + q) ∧ ∀ x, F gs v b x (n + i) = F gs v b x w := by
  by_cases hp : ∃ p, isP p ∧ n + p ∈ (gs[i]).inputs
  · obtain ⟨p, hp1, hp2⟩ := hp
    rcases h.hP p hp1 i hi hp2 with hpi | ⟨_, hc | ⟨w, _, hw1, hw2, hw3⟩⟩
    · exact (h.disj i hk hpi).elim
    · exact Or.inl hc
    · exact Or.inr ⟨w, hw1, hw2, hw3⟩
  · have hnp : ∀ w ∈ (gs[i]).inputs, ∀ q, isP q → w ≠ n + q := by
      intro w hw q hq e
      exact hp ⟨q, hq, e ▸ hw⟩
    rcases h.hK i hi hk with hc | ⟨w0, hw0, c, hc⟩ | ⟨w, hw, hw1, hw2⟩
    · exact Or.inl hc
    · have hg : gs[i] ∈ gs := List.getElem_mem hi
      obtain ⟨hop, hlen⟩ := h.fan _ hg
      have hnt := h.nt _ hg
      have hc0 : ∃ c0 : Bool, ∀ x : Fin n → Bool, (if w0 < n + i then F gs v b x w0 else false) = c0 := by
        by_cases hlt : w0 < n + i
        · exact ⟨c, fun x => by simp [hlt, hc x]⟩
        · exact ⟨false, fun x => by simp [hlt]⟩
      obtain ⟨c0, hc0⟩ := hc0
      have key := const_input (gs[i]).op (gs[i]).inputs
        (fun (x : Fin n → Bool) (w : ℕ) => if w < n + i then F gs v b x w else false)
        hop hlen hnt w0 hw0 c0 hc0
      rcases key with ⟨c', hc'⟩ | ⟨o, ho, heq⟩
      · exact Or.inl ⟨c', fun x => (F_gate gs v b x i hi).trans (hc' x)⟩
      · by_cases hlt : o < n + i
        · refine Or.inr ⟨o, hlt, hnp o ho, fun x => ?_⟩
          have := (F_gate gs v b x i hi).trans (heq x)
          simpa [hlt] using this
        · refine Or.inl ⟨false, fun x => ?_⟩
          have := (F_gate gs v b x i hi).trans (heq x)
          simpa [hlt] using this
    · exact Or.inr ⟨w, hw1, hnp w hw, hw2⟩

def Good (n len : ℕ) (vv : ℕ) (isK isP : ℕ → Prop) (u : ℕ) : Prop :=
  (u < n ∧ u ≠ vv) ∨ ∃ i, i < len ∧ u = n + i ∧ ¬ isK i ∧ ¬ isP i

def Sem {n : ℕ} (gs : List Gate) (v : Fin n) (b : Bool) (isK isP : ℕ → Prop) (w : ℕ) :
    Bool ⊕ ℕ → Prop
  | Sum.inl c => ∀ x, F gs v b x w = c
  | Sum.inr u => Good n gs.length v.val isK isP u ∧ u ≤ w ∧ ∀ x, F gs v b x w = F gs v b x u

lemma resolve {n : ℕ} {gs : List Gate} {v : Fin n} {b : Bool} {isK isP : ℕ → Prop}
    (h : Hyp gs v b isK isP) :
    ∀ w, w < n + gs.length → (∀ q, isP q → w ≠ n + q) → ∃ r, Sem gs v b isK isP w r := by
  intro w
  induction w using Nat.strong_induction_on with
  | _ w ih =>
    intro hw hnp
    by_cases hwn : w < n
    · by_cases hv : w = v.val
      · refine ⟨Sum.inl b, fun x => ?_⟩
        rw [F_input gs v b x w hwn]
        have e : (⟨w, hwn⟩ : Fin n) = v := Fin.ext hv
        rw [e]
        simp
      · exact ⟨Sum.inr w, Or.inl ⟨hwn, hv⟩, le_refl _, fun _ => rfl⟩
    · obtain ⟨i, rfl⟩ : ∃ i, w = n + i := ⟨w - n, by omega⟩
      have hi : i < gs.length := by omega
      by_cases hk : isK i
      · rcases KA h i hi hk with ⟨c, hc⟩ | ⟨w', hw1, hw2, hw3⟩
        · exact ⟨Sum.inl c, hc⟩
        · obtain ⟨r, hr⟩ := ih w' hw1 (by omega) hw2
          cases r with
          | inl c => exact ⟨Sum.inl c, fun x => (hw3 x).trans (hr x)⟩
          | inr u =>
            exact ⟨Sum.inr u, hr.1, by have := hr.2.1; omega, fun x => (hw3 x).trans (hr.2.2 x)⟩
      · have hp : ¬ isP i := fun hp => hnp i hp rfl
        exact ⟨Sum.inr (n + i), Or.inr ⟨i, hi, rfl, hk, hp⟩, le_refl _, fun _ => rfl⟩

open Classical in

noncomputable def kappa (isK isP : ℕ → Prop) (k : ℕ) : ℕ :=
  ((Finset.range k).filter fun i => ¬ isK i ∧ ¬ isP i).card

lemma kappa_zero (isK isP : ℕ → Prop) : kappa isK isP 0 = 0 := by
  simp [kappa]

lemma kappa_succ_kept (isK isP : ℕ → Prop) (k : ℕ) (hk : ¬ isK k ∧ ¬ isP k) :
    kappa isK isP (k + 1) = kappa isK isP k + 1 := by
  classical
  unfold kappa
  rw [Finset.range_add_one, Finset.filter_insert]
  split_ifs
  exact Finset.card_insert_of_notMem (by simp)

lemma kappa_succ_not (isK isP : ℕ → Prop) (k : ℕ) (hk : ¬ (¬ isK k ∧ ¬ isP k)) :
    kappa isK isP (k + 1) = kappa isK isP k := by
  classical
  unfold kappa
  rw [Finset.range_add_one, Finset.filter_insert]
  split_ifs
  rfl

lemma kappa_mono (isK isP : ℕ → Prop) {i k : ℕ} (hik : i ≤ k) :
    kappa isK isP i ≤ kappa isK isP k := by
  classical
  unfold kappa
  exact Finset.card_le_card (Finset.filter_subset_filter _ (Finset.range_mono hik))

lemma kappa_le (isK isP : ℕ → Prop) (k : ℕ) : kappa isK isP k ≤ k := by
  classical
  unfold kappa
  exact (Finset.card_filter_le _ _).trans (by simp)

lemma kappa_lt (isK isP : ℕ → Prop) {i k : ℕ} (hik : i < k) (hk : ¬ isK i ∧ ¬ isP i) :
    kappa isK isP i < kappa isK isP k := by
  have h1 := kappa_succ_kept isK isP i hk
  have h2 := kappa_mono isK isP (show i + 1 ≤ k from hik)
  omega

noncomputable def rmap (n : ℕ) (isK isP : ℕ → Prop) (u : ℕ) : ℕ :=
  if u < n then u else n + kappa isK isP (u - n)

open Classical in
noncomputable def res {n : ℕ} {gs : List Gate} {v : Fin n} {b : Bool} {isK isP : ℕ → Prop}
    (h : Hyp gs v b isK isP) (w : ℕ) : Bool ⊕ ℕ :=
  if hw : w < n + gs.length ∧ ∀ q, isP q → w ≠ n + q then
    Classical.choose (resolve h w hw.1 hw.2) else Sum.inl false

lemma res_spec {n : ℕ} {gs : List Gate} {v : Fin n} {b : Bool} {isK isP : ℕ → Prop}
    (h : Hyp gs v b isK isP) (w : ℕ) (hw1 : w < n + gs.length) (hw2 : ∀ q, isP q → w ≠ n + q) :
    Sem gs v b isK isP w (res h w) := by
  unfold res
  split_ifs with hc
  · exact Classical.choose_spec (resolve h w hc.1 hc.2)
  · exact (hc ⟨hw1, hw2⟩).elim

noncomputable def tau {n : ℕ} {gs : List Gate} {v : Fin n} {b : Bool} {isK isP : ℕ → Prop}
    (h : Hyp gs v b isK isP) (k w : ℕ) : Bool ⊕ ℕ :=
  if w < n + k then (res h w).map id (rmap n isK isP) else Sum.inl false

open Classical in
noncomputable def mk {n : ℕ} {gs : List Gate} {v : Fin n} {b : Bool} {isK isP : ℕ → Prop}
    (h : Hyp gs v b isK isP) (k : ℕ) : Option Gate :=
  if ¬ isK k ∧ ¬ isP k then some (newGate (gs.getD k ⟨GateOp.or, []⟩) (tau h k)) else none

noncomputable def dgates {n : ℕ} {gs : List Gate} {v : Fin n} {b : Bool} {isK isP : ℕ → Prop}
    (h : Hyp gs v b isK isP) (k : ℕ) : List Gate :=
  (List.range k).filterMap (mk h)

lemma dgates_succ_kept {n : ℕ} {gs : List Gate} {v : Fin n} {b : Bool} {isK isP : ℕ → Prop}
    (h : Hyp gs v b isK isP) (k : ℕ) (hk : ¬ isK k ∧ ¬ isP k) :
    dgates h (k + 1) = dgates h k ++ [newGate (gs.getD k ⟨GateOp.or, []⟩) (tau h k)] := by
  simp [dgates, List.range_succ, List.filterMap_append, mk, hk]

lemma dgates_succ_not {n : ℕ} {gs : List Gate} {v : Fin n} {b : Bool} {isK isP : ℕ → Prop}
    (h : Hyp gs v b isK isP) (k : ℕ) (hk : ¬ (¬ isK k ∧ ¬ isP k)) :
    dgates h (k + 1) = dgates h k := by
  simp [dgates, List.range_succ, List.filterMap_append, mk, hk]

lemma inv {n : ℕ} {gs : List Gate} {v : Fin n} {b : Bool} {isK isP : ℕ → Prop}
    (h : Hyp gs v b isK isP) (x : Fin n → Bool) :
    ∀ k, k ≤ gs.length →
      (runGates (dgates h k) (List.ofFn x)).length = n + kappa isK isP k ∧
      ∀ u, Good n gs.length v.val isK isP u → u < n + k →
        (runGates (dgates h k) (List.ofFn x)).getD (rmap n isK isP u) false = F gs v b x u := by
  intro k
  induction k with
  | zero =>
    intro _
    refine ⟨by simp [dgates, runGates, kappa_zero], ?_⟩
    intro u hg hu
    rcases hg with ⟨hun, huv⟩ | ⟨i, _, rfl, _, _⟩
    · simp only [rmap, hun, ↓reduceIte]
      exact input_ok gs _ v b x u hun huv
    · omega
  | succ k ih =>
    intro hk
    have hklt : k < gs.length := by omega
    obtain ⟨ihlen, ihval⟩ := ih (by omega)
    by_cases hkept : ¬ isK k ∧ ¬ isP k
    ·
      have e := dgates_succ_kept h k hkept
      have hrun : runGates (dgates h (k + 1)) (List.ofFn x) =
          stepWire (runGates (dgates h k) (List.ofFn x))
            (newGate (gs.getD k ⟨GateOp.or, []⟩) (tau h k)) := by
        rw [e, runGates_append]
        rfl
      refine ⟨?_, ?_⟩
      · rw [hrun, kappa_succ_kept isK isP k hkept]
        simp [stepWire, ihlen]
        omega
      · intro u hg hu
        rcases hg with ⟨hun, huv⟩ | ⟨i, hi, rfl, hiK, hiP⟩
        · simp only [rmap, hun, ↓reduceIte]
          exact input_ok gs _ v b x u hun huv
        · have hrm : rmap n isK isP (n + i) = n + kappa isK isP i := by
            simp [rmap]
          rw [hrm, hrun]
          by_cases hik : i < k
          · have hlt : n + kappa isK isP i < (runGates (dgates h k) (List.ofFn x)).length := by
              rw [ihlen]
              have := kappa_lt isK isP hik ⟨hiK, hiP⟩
              omega
            rw [stepWire, getD_append_lt _ _ _ _ hlt, ← hrm]
            exact ihval (n + i) (Or.inr ⟨i, hi, rfl, hiK, hiP⟩) (by omega)
          · have hik' : i = k := by omega
            subst hik'
            have hge : (runGates (dgates h i) (List.ofFn x)).length ≤ n + kappa isK isP i := by
              rw [ihlen]
            rw [stepWire, getD_append_ge _ _ _ _ hge, ihlen, Nat.sub_self]
            simp only [List.getD_cons_zero]
            rw [F_gate gs v b x i hklt, List.getD_eq_getElem _ _ hklt]
            apply newGate_eval (fun u => (runGates (dgates h i) (List.ofFn x)).getD u false)
              (fun w => if w < n + i then F gs v b x w else false) (tau h i) (gs[i])
              (h.fan _ (List.getElem_mem hklt)).1 (h.nt _ (List.getElem_mem hklt))
            intro w hw
            by_cases hwk : w < n + i
            · have hnp : ∀ q, isP q → w ≠ n + q := by
                intro q hq e'
                subst e'
                rcases h.hP q hq i hklt hw with hpk | ⟨hkk, _⟩
                · exact hkept.2 hpk
                · exact hkept.1 hkk
              have spec := res_spec h w (by omega) hnp
              have ht : tau h i w = (res h w).map id (rmap n isK isP) := by
                simp [tau, hwk]
              rw [ht]
              cases hres : res h w with
              | inl c =>
                rw [hres] at spec
                refine ⟨fun c' hc' => ?_, fun u' hu' => ?_⟩
                · have : c = c' := by simpa using hc'
                  simp [hwk, ← this, spec x]
                · simp at hu'
              | inr u =>
                rw [hres] at spec
                obtain ⟨hgood, hle, hsame⟩ := spec
                refine ⟨fun c' hc' => ?_, fun u' hu' => ?_⟩
                · simp at hc'
                · have : rmap n isK isP u = u' := by simpa using hu'
                  rw [← this]
                  simp only [hwk, ↓reduceIte]
                  rw [hsame x]
                  exact ihval u hgood (by omega)
            · have ht : tau h i w = Sum.inl false := by
                simp [tau, hwk]
              rw [ht]
              refine ⟨fun c' hc' => ?_, fun u' hu' => ?_⟩
              · have : false = c' := by simpa using hc'
                simp [hwk, ← this]
              · simp at hu'
    ·
      have e := dgates_succ_not h k hkept
      rw [e, kappa_succ_not isK isP k hkept]
      refine ⟨ihlen, ?_⟩
      intro u hg hu
      rcases hg with ⟨hun, huv⟩ | ⟨i, hi, rfl, hiK, hiP⟩
      · simp only [rmap, hun, ↓reduceIte]
        exact input_ok gs _ v b x u hun huv
      · have hik : i ≠ k := fun e' => hkept (e' ▸ ⟨hiK, hiP⟩)
        exact ihval (n + i) (Or.inr ⟨i, hi, rfl, hiK, hiP⟩) (by omega)

theorem core {n : ℕ} (gs : List Gate) (out : ℕ) (v : Fin n) (b : Bool) (isK isP : ℕ → Prop)
    (h : Hyp gs v b isK isP) (hout : ∀ p, isP p → n + p ≠ out)
    (hfalse : ∃ y : Fin n → Bool, F gs v b y out = false) :
    ∃ D : Circuit, FanInTwo D ∧ D.size = kappa isK isP gs.length ∧
      ∀ x : Fin n → Bool, D.eval (List.ofFn x) = F gs v b x out := by
  classical
  let o' : ℕ := match (if out < n + gs.length then res h out else Sum.inl false) with
    | Sum.inl _ => n + gs.length
    | Sum.inr u => rmap n isK isP u
  refine ⟨⟨dgates h gs.length, o'⟩, ?_, ?_, ?_⟩
  · intro g hg
    obtain ⟨k, hk, hmk⟩ := List.mem_filterMap.mp hg
    have hklt : k < gs.length := List.mem_range.mp hk
    unfold mk at hmk
    split_ifs at hmk with hkept
    have e : g = newGate (gs.getD k ⟨GateOp.or, []⟩) (tau h k) := (Option.some.inj hmk).symm
    rw [e, List.getD_eq_getElem _ _ hklt]
    obtain ⟨hop, hlen⟩ := h.fan _ (List.getElem_mem hklt)
    obtain ⟨h1, h2⟩ := newGate_fan (tau h k) (gs[k]) hop hlen
    refine ⟨?_, h2⟩
    rcases h1 with h1 | h1 | h1 <;> simp [h1]
  · have := (inv h (fun _ => false) gs.length (le_refl _)).1
    rw [runGates_length] at this
    simp only [List.length_ofFn] at this
    show (dgates h gs.length).length = _
    omega
  · intro x
    obtain ⟨hlen, hval⟩ := inv h x gs.length (le_refl _)
    show (runGates (dgates h gs.length) (List.ofFn x)).getD o' false = _
    have hbeyond : (runGates (dgates h gs.length) (List.ofFn x)).getD (n + gs.length) false = false := by
      apply List.getD_eq_default
      rw [hlen]
      have := kappa_le isK isP gs.length
      omega
    by_cases ho : out < n + gs.length
    · have spec := res_spec h out ho (fun q hq e => hout q hq e.symm)
      cases hres : res h out with
      | inl c =>
        rw [hres] at spec
        have ho' : o' = n + gs.length := by simp [o', ho, hres]
        obtain ⟨y, hy⟩ := hfalse
        have hc : c = false := by rw [← spec y, hy]
        rw [ho', hbeyond, spec x, hc]
      | inr u =>
        rw [hres] at spec
        obtain ⟨hgood, hle, hsame⟩ := spec
        have ho' : o' = rmap n isK isP u := by simp [o', ho, hres]
        rw [ho', hsame x]
        exact hval u hgood (by omega)
    · have ho' : o' = n + gs.length := by simp [o', ho]
      rw [ho', hbeyond]
      unfold F
      symm
      apply List.getD_eq_default
      rw [runGates_length]
      simp only [List.length_ofFn]
      omega

end PEqualNP.Outside.L_lib_3414_aux

open PEqualNP.Outside.L_lib_3414_aux PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity in
theorem PEqualNP.Outside.L_lib_3414 : (∀ (n : ℕ) (C : PEqualNP.CircuitLowerBounds.Circuit) (v : Fin n) (b : Bool) (K P : Finset (Fin C.gates.length)), PEqualNP.MetaComplexity.FanInTwo C → (∀ g ∈ C.gates, g.op = PEqualNP.CircuitLowerBounds.GateOp.not → g.inputs.length = 1) → (∃ y : Fin n → Bool, C.eval (List.ofFn (Function.update y v b)) = false) → Disjoint K P → (∀ j ∈ K, (∃ c : Bool, ∀ x : Fin n → Bool, (C.wires (List.ofFn (Function.update x v b))).getD (n + j.val) false = c) ∨ (∃ w ∈ (C.gates.get j).inputs, ∃ c : Bool, ∀ x : Fin n → Bool, (C.wires (List.ofFn (Function.update x v b))).getD w false = c) ∨ ∃ w ∈ (C.gates.get j).inputs, w < n + j.val ∧ ∀ x : Fin n → Bool, (C.wires (List.ofFn (Function.update x v b))).getD (n + j.val) false = (C.wires (List.ofFn (Function.update x v b))).getD w false) → (∀ p ∈ P, n + p.val ≠ C.output ∧ ∀ k : Fin C.gates.length, n + p.val ∈ (C.gates.get k).inputs → k ∈ P ∨ (k ∈ K ∧ ((∃ c : Bool, ∀ x : Fin n → Bool, (C.wires (List.ofFn (Function.update x v b))).getD (n + k.val) false = c) ∨ ∃ w ∈ (C.gates.get k).inputs, w < n + k.val ∧ w ≠ n + p.val ∧ (w < n ∨ ∀ q ∈ P, w ≠ n + q.val) ∧ ∀ x : Fin n → Bool, (C.wires (List.ofFn (Function.update x v b))).getD (n + k.val) false = (C.wires (List.ofFn (Function.update x v b))).getD w false))) → ∃ D : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo D ∧ D.size + K.card + P.card ≤ C.size ∧ ∀ x : Fin n → Bool, D.eval (List.ofFn x) = C.eval (List.ofFn (Function.update x v b))) := by
  classical
  intro n C v b K P hfan hnot hy hdisj hK hP
  let isK : ℕ → Prop := fun i => ∃ hi : i < C.gates.length, (⟨i, hi⟩ : Fin C.gates.length) ∈ K
  let isP : ℕ → Prop := fun i => ∃ hi : i < C.gates.length, (⟨i, hi⟩ : Fin C.gates.length) ∈ P
  have hyp : Hyp C.gates v b isK isP := by
    refine ⟨?_, hnot, ?_, ?_, ?_⟩
    · intro g hg
      obtain ⟨h1, h2⟩ := hfan g hg
      refine ⟨?_, h2⟩
      simpa using h1
    · rintro i ⟨hi, hiK⟩ ⟨_, hiP⟩
      exact (Finset.disjoint_left.mp hdisj hiK) hiP
    · rintro i hi ⟨_, hiK⟩
      exact hK ⟨i, hi⟩ hiK
    · rintro p ⟨hp, hpP⟩ k hk hmem
      rcases (hP ⟨p, hp⟩ hpP).2 ⟨k, hk⟩ hmem with hkP | ⟨hkK, hc | ⟨w, hw, hw1, hw2, hw3, hw4⟩⟩
      · exact Or.inl ⟨hk, hkP⟩
      · exact Or.inr ⟨⟨hk, hkK⟩, Or.inl hc⟩
      · refine Or.inr ⟨⟨hk, hkK⟩, Or.inr ⟨w, hw, hw1, ?_, hw4⟩⟩
        rintro q ⟨hq, hqP⟩ e
        rcases hw3 with h3 | h3
        · omega
        · exact h3 ⟨q, hq⟩ hqP e
  have hout : ∀ p, isP p → n + p ≠ C.output := by
    rintro p ⟨hp, hpP⟩
    exact (hP ⟨p, hp⟩ hpP).1
  obtain ⟨D, hD1, hD2, hD3⟩ := core C.gates C.output v b isK isP hyp hout hy
  refine ⟨D, hD1, ?_, fun x => hD3 x⟩
  have hKc : K.card = ((Finset.range C.gates.length).filter isK).card := by
    rw [← Finset.card_map Fin.valEmbedding]
    congr 1
    ext i
    simp only [Finset.mem_map, Fin.valEmbedding_apply, Finset.mem_filter, Finset.mem_range]
    constructor
    · rintro ⟨j, hj, rfl⟩
      exact ⟨j.isLt, j.isLt, hj⟩
    · rintro ⟨_, hi, hiK⟩
      exact ⟨⟨i, hi⟩, hiK, rfl⟩
  have hPc : P.card = ((Finset.range C.gates.length).filter isP).card := by
    rw [← Finset.card_map Fin.valEmbedding]
    congr 1
    ext i
    simp only [Finset.mem_map, Fin.valEmbedding_apply, Finset.mem_filter, Finset.mem_range]
    constructor
    · rintro ⟨j, hj, rfl⟩
      exact ⟨j.isLt, j.isLt, hj⟩
    · rintro ⟨_, hi, hiP⟩
      exact ⟨⟨i, hi⟩, hiP, rfl⟩
  rw [hD2, hKc, hPc]
  have hκ : kappa isK isP C.gates.length =
      ((Finset.range C.gates.length).filter fun i => ¬ isK i ∧ ¬ isP i).card := by
    unfold kappa
    congr
  rw [hκ]
  show _ ≤ C.gates.length
  rw [Finset.card_filter, Finset.card_filter, Finset.card_filter, ← Finset.sum_add_distrib,
    ← Finset.sum_add_distrib]
  calc _ ≤ ∑ _i ∈ Finset.range C.gates.length, 1 := by
        apply Finset.sum_le_sum
        intro i _
        have hd := hyp.disj i
        split_ifs <;> first | omega | (exfalso; tauto)
    _ = C.gates.length := by simp
