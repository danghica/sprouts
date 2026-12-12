import { defineRailway, project, service, volume } from "railway/iac";

export default defineRailway(() => {
  const sproutsVolume = volume("sprouts-volume", { alerts: { usage: { "100": {}, "80": {}, "95": {} } }, allowOnlineResize: true, region: "europe-west4-drams3a", sizeMB: 5000 });
  const sprouts = service("sprouts", {
    build: { buildEnvironment: "V3", builder: "DOCKERFILE", dockerfilePath: "Dockerfile" },
    healthcheck: "/health",
    healthcheckTimeout: 300,
    deploy: { restartPolicyType: "ON_FAILURE", restartPolicyMaxRetries: 5 },
    replicas: { "europe-west4-drams3a": 1 },
    volumeMounts: { "/data": sproutsVolume },
  });

  return project("sprouts", {
    id: "d5dc9c39-a10e-47ee-88e4-8709b910a8f0",
    variables: { managed: false },
    resources: [sprouts, sproutsVolume],
  });
});
