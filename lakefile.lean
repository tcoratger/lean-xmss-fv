import Lake
open Lake DSL

package «lean-xmss-fv»

-- The EVM semantics and its program logic.
require «EthLib» from git "https://github.com/ethereum/EthLib" @ "9628260d5355f7ab5cee0583c1923646150d0fc1"
-- The scheme and its Keccak-256.
require leanxmss from git "https://github.com/ethereum/lean-xmss" @ "58a2b86475946f5d0bce7545176193f5cce332e5" / "formal"

@[default_target]
lean_lib LeanXmssFv where
  -- EthLib's modules use the module system, so the modules that import them do too.
  requiresModuleSystem := true

/-- The check of the axioms of the main theorems. -/
lean_lib Checks where
  requiresModuleSystem := true
