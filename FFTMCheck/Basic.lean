import Mathlib

/-!
Copyright (c) 2026 Alexis Eleanor Fagan.

# Fagan Fractal Truth Machine: kernel-check target

Authored by Alexis Eleanor Fagan.

This file formalizes a single finite bit-level local law, recursive packed-state
address processing, an infinite finitely generated truth function on finite bit
addresses, a concrete CNF syntax/semantics, and the exact conditional bridge
from a polynomial exact SAT decoder to P = NP.

It deliberately does *not* assert the missing SAT correctness theorem for the
naive Rule-110 readout; instead it proves a counterexample to that naive map.
-/

namespace FaganFractalTruthMachine

-- One finite bit-level truth-table constant.
def bitNat : Bool → ℕ
  | false => 0
  | true => 1

def neighbourhoodIndex (l c r : Bool) : ℕ :=
  4 * bitNat l + 2 * bitNat c + bitNat r

def magicLookup (K : ℕ) (l c r : Bool) : Bool :=
  K.testBit (neighbourhoodIndex l c r)

def FAGAN_MAGIC : ℕ := 110

theorem fagan_magic_truth_table :
    magicLookup FAGAN_MAGIC false false false = false ∧
    magicLookup FAGAN_MAGIC false false true  = true  ∧
    magicLookup FAGAN_MAGIC false true  false = true  ∧
    magicLookup FAGAN_MAGIC false true  true  = true  ∧
    magicLookup FAGAN_MAGIC true  false false = false ∧
    magicLookup FAGAN_MAGIC true  false true  = true  ∧
    magicLookup FAGAN_MAGIC true  true  false = true  ∧
    magicLookup FAGAN_MAGIC true  true  true  = false := by
  native_decide

-- Exact finite packed-state evolution.
def leftBit (x i : ℕ) : Bool :=
  if i = 0 then false else x.testBit (i - 1)

def packedCell (K x i : ℕ) : Bool :=
  magicLookup K (leftBit x i) (x.testBit i) (x.testBit (i + 1))

def packedStep (K width x : ℕ) : ℕ :=
  ∑ i in Finset.range width,
    if packedCell K x i then 2 ^ i else 0

def injectAddressBit (width state : ℕ) (b : Bool) : ℕ :=
  (2 * state + bitNat b) % (2 ^ width)

def runAddressAux (K width : ℕ) : List Bool → ℕ → ℕ
  | [], state => state
  | b :: bs, state =>
      runAddressAux K width bs
        (packedStep K width (injectAddressBit width state b))

theorem runAddressAux_append
    (K width : ℕ) (xs ys : List Bool) (state : ℕ) :
    runAddressAux K width (xs ++ ys) state =
      runAddressAux K width ys (runAddressAux K width xs state) := by
  induction xs generalizing state with
  | nil => simp [runAddressAux]
  | cons b bs ih => simp [runAddressAux, ih]

-- Infinite, finitely generated truth function on unbounded finite addresses.
def fractalBit (address : List Bool) : Bool :=
  let width := address.length + 1
  let finalState := runAddressAux FAGAN_MAGIC width address 1
  finalState.testBit 0

theorem fractalBit_uses_fixed_magic (address : List Bool) :
    fractalBit address =
      (runAddressAux FAGAN_MAGIC (address.length + 1) address 1).testBit 0 := by
  rfl

-- Explicit primitive accounting model: one bounded-width sweep per address bit.
def queryCost (address : List Bool) : ℕ :=
  address.length * (address.length + 1)

theorem queryCost_quadratic (address : List Bool) :
    queryCost address ≤ (address.length + 1) ^ 2 := by
  simp [queryCost, pow_two]
  omega

-- CNF syntax and semantics.
structure Literal where
  var : ℕ
  positive : Bool
  deriving DecidableEq, Repr

abbrev Clause := List Literal

structure CNF where
  vars : ℕ
  clauses : List Clause
  deriving DecidableEq, Repr

def evalLiteral (a : ℕ → Bool) (l : Literal) : Bool :=
  if l.positive then a l.var else !(a l.var)

def evalClause (a : ℕ → Bool) (C : Clause) : Bool :=
  C.any (evalLiteral a)

def evalCNF (a : ℕ → Bool) (F : CNF) : Bool :=
  F.clauses.all (evalClause a)

def Satisfiable (F : CNF) : Prop :=
  ∃ a : ℕ → Bool, evalCNF a F = true

-- Syntax-only serialization; no satisfiability oracle is used.
def encodeNat (n : ℕ) : List Bool :=
  List.replicate n true ++ [false]

def encodeLiteral (l : Literal) : List Bool :=
  l.positive :: encodeNat l.var

def encodeClause (C : Clause) : List Bool :=
  encodeNat C.length ++ C.flatMap encodeLiteral

def encodeCNF (F : CNF) : List Bool :=
  encodeNat F.vars ++
  encodeNat F.clauses.length ++
  F.clauses.flatMap encodeClause

def faganSATBit (F : CNF) : Bool :=
  fractalBit (encodeCNF F)

def CNF.bitSize (F : CNF) : ℕ :=
  (encodeCNF F).length

theorem faganSATBit_queryCost_poly (F : CNF) :
    queryCost (encodeCNF F) ≤ (F.bitSize + 1) ^ 2 := by
  simpa [CNF.bitSize] using queryCost_quadratic (encodeCNF F)

-- The concrete semantic target, intentionally not assumed.
def FaganSATCorrect : Prop :=
  ∀ F : CNF, faganSATBit F = true ↔ Satisfiable F

def emptyClauseCNF : CNF :=
  { vars := 0, clauses := [[]] }

theorem emptyClauseCNF_unsat : ¬ Satisfiable emptyClauseCNF := by
  simp [Satisfiable, evalCNF, evalClause, emptyClauseCNF]

theorem emptyClauseCNF_naive_readout :
    faganSATBit emptyClauseCNF = true := by
  native_decide

theorem naive_faganSATCorrect_is_false : ¬ FaganSATCorrect := by
  intro h
  have hsat : Satisfiable emptyClauseCNF :=
    (h emptyClauseCNF).mp emptyClauseCNF_naive_readout
  exact emptyClauseCNF_unsat hsat

-- Abstract complexity bridge.
abbrev Language := CNF → Prop

def PEqNP (InP InNP : Language → Prop) : Prop :=
  ∀ L, InP L ↔ InNP L

def NPComplete
    (InNP : Language → Prop)
    (Reduces : Language → Language → Prop)
    (S : Language) : Prop :=
  InNP S ∧ ∀ L, InNP L → Reduces L S

structure PolynomialDecoder (L : Language) where
  run : CNF → Bool
  steps : CNF → ℕ
  exponent : ℕ
  correct : ∀ F, run F = true ↔ L F
  stepBound : ∀ F, steps F ≤ (F.bitSize + 1) ^ exponent

def faganSATSteps (F : CNF) : ℕ :=
  queryCost (encodeCNF F)

def faganSATDecoder (hCorrect : FaganSATCorrect) :
    PolynomialDecoder Satisfiable where
  run := faganSATBit
  steps := faganSATSteps
  exponent := 2
  correct := hCorrect
  stepBound := by
    intro F
    exact faganSATBit_queryCost_poly F

def CostModelRecognizesPolynomialDecoders (InP : Language → Prop) : Prop :=
  ∀ {L : Language}, PolynomialDecoder L → InP L

theorem p_eq_np_of_sat_in_p
    (InP InNP : Language → Prop)
    (Reduces : Language → Language → Prop)
    (hPsubNP : ∀ L, InP L → InNP L)
    (hReduction : ∀ {L K}, Reduces L K → InP K → InP L)
    (hComplete : NPComplete InNP Reduces Satisfiable)
    (hSATP : InP Satisfiable) :
    PEqNP InP InNP := by
  intro L
  constructor
  · exact hPsubNP L
  · intro hLNP
    exact hReduction (hComplete.2 L hLNP) hSATP

theorem p_eq_np_of_fagan_fractal_sat
    (InP InNP : Language → Prop)
    (Reduces : Language → Language → Prop)
    (hPsubNP : ∀ L, InP L → InNP L)
    (hReduction : ∀ {L K}, Reduces L K → InP K → InP L)
    (hCost : CostModelRecognizesPolynomialDecoders InP)
    (hComplete : NPComplete InNP Reduces Satisfiable)
    (hCorrect : FaganSATCorrect) :
    PEqNP InP InNP := by
  have hSATP : InP Satisfiable := hCost (faganSATDecoder hCorrect)
  exact p_eq_np_of_sat_in_p
    InP InNP Reduces hPsubNP hReduction hComplete hSATP

structure FixedFractalDecoder (L : Language) where
  rule : ℕ
  encode : CNF → List Bool
  run : ℕ → List Bool → Bool
  correct : ∀ F, run rule (encode F) = true ↔ L F
  encodeExponent : ℕ
  encodeLengthBound : ∀ F,
    (encode F).length ≤ (F.bitSize + 1) ^ encodeExponent
  cost : CNF → ℕ
  exponent : ℕ
  costBound : ∀ F,
    cost F ≤ (F.bitSize + 1) ^ exponent

def FixedFractalDecoder.toPolynomialDecoder
    {L : Language} (D : FixedFractalDecoder L) : PolynomialDecoder L where
  run := fun F => D.run D.rule (D.encode F)
  steps := D.cost
  exponent := D.exponent
  correct := D.correct
  stepBound := D.costBound

def ExistsPolynomialFixedFractalSAT : Prop :=
  Nonempty (FixedFractalDecoder Satisfiable)

theorem sat_in_p_of_fixed_fractal_decoder
    (InP : Language → Prop)
    (hCost : CostModelRecognizesPolynomialDecoders InP)
    (D : FixedFractalDecoder Satisfiable) :
    InP Satisfiable := by
  exact hCost D.toPolynomialDecoder

theorem p_eq_np_of_fixed_fractal_sat
    (InP InNP : Language → Prop)
    (Reduces : Language → Language → Prop)
    (hPsubNP : ∀ L, InP L → InNP L)
    (hReduction : ∀ {L K}, Reduces L K → InP K → InP L)
    (hCost : CostModelRecognizesPolynomialDecoders InP)
    (hComplete : NPComplete InNP Reduces Satisfiable)
    (D : FixedFractalDecoder Satisfiable) :
    PEqNP InP InNP := by
  have hSATP : InP Satisfiable :=
    sat_in_p_of_fixed_fractal_decoder InP hCost D
  exact p_eq_np_of_sat_in_p
    InP InNP Reduces hPsubNP hReduction hComplete hSATP

end FaganFractalTruthMachine

#print axioms FaganFractalTruthMachine.fagan_magic_truth_table
#print axioms FaganFractalTruthMachine.runAddressAux_append
#print axioms FaganFractalTruthMachine.queryCost_quadratic
#print axioms FaganFractalTruthMachine.emptyClauseCNF_unsat
#print axioms FaganFractalTruthMachine.emptyClauseCNF_naive_readout
#print axioms FaganFractalTruthMachine.naive_faganSATCorrect_is_false
#print axioms FaganFractalTruthMachine.p_eq_np_of_fagan_fractal_sat
#print axioms FaganFractalTruthMachine.p_eq_np_of_fixed_fractal_sat
